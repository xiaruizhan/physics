"""Compare propagated Coulomb waves with an analytical density per Hartree."""
import argparse
import json
from pathlib import Path
import numpy as np
from src.continuum import continuum, cross_section, sum_rule, stobbe
from src.hydrogen import HARTREE_TO_EV


def run():
    k = np.linspace(0,4,81)
    reference = stobbe(k)
    meshes = []
    for n in [400,800,1600,3200,6400]:
        y = continuum(k,steps=n)
        meshes.append(dict(steps=n,max_relative=float(np.max(abs(y/reference-1)))))
    tail = float(np.max(abs(continuum(k,radius=40.,steps=8000)/y-1)))
    bound, free = sum_rule()
    passed = (meshes[-1]['max_relative']<1e-7 and tail<1e-7
              and abs(bound+free-1)<1e-8 and np.all(y>0))
    return dict(schema='xas-coulomb/1', system='H 1s continuum', kind='analytic-verification',
                eligible_for_material_ranking=False, radial_cutoff_bohr=32., meshes=meshes,
                radius_40_max_change=tail, bound_analytic=bound, free_analytic=free,
                trk_analytic=bound+free, photon_eV=((1+k*k)*HARTREE_TO_EV/2).tolist(),
                sigma_Mb=cross_section(y).tolist(), analytic_Mb=cross_section(reference).tolist(),
                passed=bool(passed))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path)
    args=p.parse_args()
    result=run()
    s=json.dumps(result,allow_nan=False,indent=2)+'\n'
    if args.output:
        args.output.write_text(s)
    else:
        print(s,end='')
    raise SystemExit(0 if result['passed'] else 1)
