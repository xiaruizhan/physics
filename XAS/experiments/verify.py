"""Offline repeatable checks. Use --atlas-root and --run-dir to also verify raw data."""
import argparse
import math
import json
from pathlib import Path
from . import energy_check as energy, continuum_check, measurement_check, currents_check, provenance, radial_check
from . import cluster_check, foils_check
from src import atlas
from . import atom_check, atomic_photo_check, dirac_check, relaxation_check, niobium, repeats_check
from .native_check import native_kernel, native_report
from src import embedding, hydrogen


def same(ref, val, key='$'):
    if type(ref) is type(val):
        if isinstance(ref, dict) and ref.keys()==val.keys():
            for k in ref:
                same(ref[k],val[k],f'{key}.{k}')
            return
        if isinstance(ref,list) and len(ref)==len(val):
            for i,(a,b) in enumerate(zip(ref,val,strict=True)):
                same(a,b,f'{key}[{i}]')
            return
        if isinstance(ref,float):
            # SCF diagnostics and BVP domain tests depend on LAPACK rounding.
            # Their recorded limits and Boolean results must still pass.
            atol = 1.e-7 if key.startswith(('atom.', 'atomic_photo.', 'relaxation.', 'dirac.')) else 2e-10
            if '.limits.' in key or '.reference.' in key:
                atol = 0.
            if math.isfinite(val) and math.isclose(ref,val,abs_tol=atol,rel_tol=1e-7):
                return
        elif ref==val:
            return
    raise ValueError(f'changed or invalid evidence at {key}')


def saved(key):
    return energy.load(energy.ROOT/'results'/(key+'.json'))


def compare(key, actual):
    if not actual.get('passed',True):
        raise ValueError(key+' has failed physical/numerical checks')
    same(saved(key),json.loads(json.dumps(actual,allow_nan=False)),key)
    print('Recomputed',key)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--atlas-root',type=Path)
    parser.add_argument('--run-dir',type=Path)
    parser.add_argument('--index',type=Path,help='private local Atlas JSONL for raw repeat checks')
    args=parser.parse_args()
    if args.index and not args.atlas_root:
        parser.error('--index requires --atlas-root')
    if bool(args.atlas_root)!=bool(args.run_dir):
        parser.error('supply both --atlas-root and --run-dir')
    compare('hydrogen',hydrogen.run_benchmark())
    compare('embedding',embedding.run_benchmark())
    with native_kernel() as kernel:
        compare('native',native_report(kernel))
    compare('radial',radial_check.run())
    compare('cluster',cluster_check.run())
    atlas.verify(saved('atlas'))
    print('Verified Atlas summary consistency, not the local source archive.')
    compare('continuum',continuum_check.run())
    compare('measurement',measurement_check.run())
    compare('energy',energy.compute())
    compare('atom',atom_check.run())
    compare('atomic_photo',atomic_photo_check.run())
    compare('relaxation',relaxation_check.run())
    compare('dirac',dirac_check.run())
    repeats_check.verify(saved('repeats'))
    currents=saved('currents')
    same(currents['summary'],currents_check.summarize(currents))
    p=saved('provenance')
    if (currents['calibration']['sha256']!=p['bmm']['sha256'] or
            p['xasdb']['sha256']!=energy.load(energy.FIXTURE)['systems']['FeO']['scans']['6cn8xf']['sha256']):
        raise ValueError('cross-source identifiers')
    if args.atlas_root:
        same(energy.load(energy.FIXTURE),energy.import_runs(args.run_dir,args.atlas_root))
        fe=args.atlas_root/currents_check.FOLDER/('NSLS2-bmm-standards-'+currents_check.VERSION[:7])/'Data/Fe'
        compare('provenance',provenance.compare(provenance.atlas_record(args.atlas_root).read_bytes(),
                                               (fe/'Fe-Wustite.xdi').read_bytes()))
        compare('currents',currents_check.compute(fe))
        compare('foils',foils_check.compute(args.atlas_root))
        compare('niobium',niobium.compute(args.atlas_root))
        if args.index:
            compare('repeats',repeats_check.compute(args.atlas_root,args.index))
        print('Verified source XDI and all archived run inputs, outputs and logs.')
    else:
        print('Reference-arm summary and provenance links checked. Raw files not replayed.')
    print('No independent scientific admission or performance certification.')


if __name__=='__main__':
    main()
