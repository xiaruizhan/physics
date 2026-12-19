"""Offline repeatable checks. Use --atlas-root and --run-dir to also verify raw data."""
import argparse
import math
import json
from pathlib import Path
from . import energy_check as energy, continuum_check, measurement_check, currents_check, provenance, radial_check
from . import aichi_ti, ti_controls, powder_check, zr_evidence, paths_check
from . import pf_evidence, pf_diagnostics, pf_crosscheck
from . import crystal_check, metal_check, fast_pf, beam_check, classic_check, classic_units
from . import projected_check, eligibility_check, core_lines_check, absorber_check
from . import promotion_check, angular_check, resolved_check, adaptive_check
from . import cluster_check, foils_check, rel_atom_check, spinor_check, candidates_check, transfer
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
            atol = 1.e-7 if key.startswith(('atom.', 'atomic_photo.', 'relaxation.', 'dirac.', 'rel_atom.', 'promotion.')) else 2e-10
            # A difference of two nearly equal SCF cross sections amplifies
            # platform rounding. Keep the cross sections and 0.5% guard strict.
            if key.startswith('spinor.checks.sensitivities.double_atom_grid.'):
                atol = 1.e-8
            if '.limits.' in key or '.reference.' in key:
                atol = 0.
            if math.isfinite(val) and math.isclose(ref,val,abs_tol=atol,rel_tol=1e-7):
                return
        elif ref==val:
            return
    detail=f' ({ref!r} vs {val!r})' if type(ref) is float and type(val) is float else ''
    raise ValueError(f'changed or invalid evidence at {key}'+detail)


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
    parser.add_argument('--pxrd',type=Path,help='local CLS Rutile.csv for optional diffraction checks')
    parser.add_argument('--zr-packet',type=Path,help='original pre-reveal Zr prediction packet')
    parser.add_argument('--pf-packet',type=Path,help='original pre-reveal PF main-arm packet')
    args=parser.parse_args()
    if args.pf_packet and not args.atlas_root:
        parser.error('--pf-packet requires --atlas-root')
    if args.zr_packet and not args.atlas_root:
        parser.error('--zr-packet requires --atlas-root')
    if args.pxrd and not args.atlas_root:
        parser.error('--pxrd requires --atlas-root')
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
    compare('rel_atom',rel_atom_check.run())
    levels=saved('rel_atom')['cases']['Nb']['extrapolated']
    s=saved('spinor')
    spinor_check.verify_raw(s,saved('niobium'))
    if args.atlas_root:
        compare('spinor',spinor_check.run(levels,args.atlas_root))
    else:
        numeric=spinor_check.run(levels)
        if not numeric['passed']:
            raise ValueError('invalid spinor controls')
        same({k:s[k] for k in numeric},numeric,'spinor')
        print('Recomputed spinor controls, excluding local measurement files.')
    screen=saved('candidates')
    candidates_check.verify(screen)
    transfer.verify(saved('transfer'),screen)
    zr_evidence.verify(saved('zr-prediction'),saved('zr-reveal'))
    if args.zr_packet:
        compare('zr-reveal',zr_evidence.replay(args.atlas_root,args.zr_packet))
    paths_check.verify(saved('paths'))
    pf_evidence.verify(saved('pf-prediction'),saved('pf-reveal'))
    pf_crosscheck.verify(saved('pf-crosscheck'))
    pf_diagnostics.verify(saved('pf-comparison'),saved('pf-reveal'),saved('paths'))
    if args.atlas_root:
        compare('paths',paths_check.run(args.atlas_root))
    if args.pf_packet:
        compare('pf-reveal',pf_evidence.replay(args.atlas_root,args.pf_packet))
        compare('pf-comparison',pf_diagnostics.run(args.atlas_root,args.pf_packet,saved('pf-reveal'),saved('paths')))
        compare('pf-crosscheck',pf_crosscheck.run(args.atlas_root,args.pf_packet))
    core_lines_check.verify(saved('core_lines'),recompute=True)
    print('Recomputed the 108 atomic reference states for the emission lines.')
    eligibility_check.verify(saved('eligibility'))
    projected_check.verify(saved('projected'))
    angular_check.verify(saved('angular_check'))
    resolved_check.verify(saved('resolved'))
    adaptive_check.verify(saved('adaptive'))
    print('Verified recorded angular diagnostics. Dense solves require a separate run.')
    promotion_check.verify(saved('promotion'))
    compare('promotion',promotion_check.run())
    for code,module in [('beam_check',beam_check),('crystal',crystal_check),('metal',metal_check),('absorber',absorber_check)]:
        module.verify(saved(code))
        if args.atlas_root:
            compare(code,module.run(args.atlas_root))
    from hashlib import sha256
    for name,digest in saved('fast_pf')['source_sha256'].items():
        if digest!=sha256((energy.ROOT/name).read_bytes()).hexdigest():
            raise ValueError('timing source changed: '+name)
    for code,module in [('classic_pf',classic_check),('classic_units',classic_units),('fast_pf',fast_pf)]:
        module.verify(saved(code))
    print('Checked stored classic program and cold-process evidence. External programs not rerun.')
    powder_check.verify(saved('powder'))
    if args.pxrd:
        compare('powder',powder_check.run(args.atlas_root,args.pxrd))
    aichi_ti.verify(saved('aichi_ti'))
    ti_controls.verify(saved('ti_controls'),screen)
    print('Checked retrospective candidate and cross-station controls.')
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
        compare('aichi_ti',aichi_ti.report(args.atlas_root))
        compare('niobium',niobium.compute(args.atlas_root))
        if args.index:
            compare('eligibility',eligibility_check.run(args.atlas_root,args.index))
            compare('repeats',repeats_check.compute(args.atlas_root,args.index))
            compare('candidates',candidates_check.compute(args.atlas_root,args.index))
            compare('transfer',transfer.compute(args.atlas_root,args.index,screen))
            compare('ti_controls',ti_controls.compute(args.atlas_root,args.index,screen))
        print('Verified source XDI and all archived run inputs, outputs and logs.')
    else:
        print('Reference-arm summary and provenance links checked. Raw files not replayed.')
    print('No independent scientific admission or performance certification.')


if __name__=='__main__':
    main()
