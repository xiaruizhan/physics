"""Frozen-potential relativistic 1s comparison. No adjustment to an observed edge."""
import argparse
import json
from pathlib import Path
from src import atom
from src.dirac import core_energy, point_energy
from src.hydrogen import HARTREE_TO_EV
from .foils_check import TABLE


def run():
    rows={}
    for name in ('Ti','Fe','Cu','Nb'):
        z,_,grid,_=TABLE[name]
        states=[]
        for hole in (0.,.5,1.):
            a=atom.solve(z,model='lda',core_hole=hole)
            d = core_energy(a)
            d2 = core_energy(a,match=.8,extent=40.)
            dense=atom.solve(z,n=4800,model='lda',core_hole=hole)
            fine=core_energy(dense)
            states.append(dict(hole=hole,mesh_change_eV=abs(fine-d)*HARTREE_TO_EV,
                               dense_dirac_1s_eV=-fine*HARTREE_TO_EV,schrodinger_1s_eV=-a.eps_1s*HARTREE_TO_EV,
                               dirac_1s_eV=-d*HARTREE_TO_EV,domain_diff_eV=abs(d2-d)*HARTREE_TO_EV))
        test=atom.solve(z,model='bare')
        rows[name]=dict(tabulated_edge_eV=grid[1],states=states,
                        point_abs_Eh=abs(core_energy(test)-point_energy(z)),
                        nr_limit_abs_Eh=abs(core_energy(atom.solve(z,model='lda'),c=1.e5)-
                                            (-states[0]['schrodinger_1s_eV']/HARTREE_TO_EV)))
    grid_diff=max(s['mesh_change_eV'] for r in rows.values() for s in r['states'])
    domain=max(s['domain_diff_eV'] for r in rows.values() for s in r['states'])
    nr=max(r['nr_limit_abs_Eh'] for r in rows.values())
    exact=max(r['point_abs_Eh'] for r in rows.values())
    return dict(version='xas-dirac-probe/1',scope='1s, point nucleus, frozen nonrelativistic LDA potential',
                eligible_for_material_ranking=False,cases=rows,domain_max_eV=domain,mesh_change_max_eV=grid_diff,
                point_max_abs_Eh=exact,nr_limit_max_abs_Eh=nr,
                passed=bool(grid_diff<.1 and domain<1e-5 and nr<.01 and exact<1e-7))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path)
    opt=p.parse_args()
    result=run()
    text=json.dumps(result,indent=2,allow_nan=False)+'\n'
    if opt.output:
        opt.output.write_text(text)
    else:
        print(text,end='')
    raise SystemExit(0 if result['passed'] else 1)
