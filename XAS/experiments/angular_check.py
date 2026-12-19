"""Offline angular convergence of two-shell unbroadened K strengths. No scans."""
import argparse
import json
from pathlib import Path

import numpy as np

from src import angular_shell as ang, foil_cluster as fc, metal, rel_atom, scattering, spinor


ELEMENTS = {'Nb':41,'Zr':40}
LOW,TOP = 3,16
OFFSET = [.125,5.125,10.125,20.125,30.125,50.125,75.125,95.125,110.125,150.125]
TAIL,STABLE = .0005,.005
MESH_MAX = 159.875
SCOPE = dict(version='angular/1',measurement_input=False,broadened=False,periodic_scf=False,
             shells=2,atom_intervals=2400,levels=list(range(LOW,TOP+1)),
             offsets_eV=OFFSET,mesh_max_offset_eV=MESH_MAX,
             axis='kinetic_eV = offset_eV + mu_eV, mu_eV = 0 for atom',
             observable='unbroadened elastic K strength / same-field single site',
             relative_tail_limit=TAIL,relative_stability_limit=STABLE,
             reference_cutoffs=[3,4,5,6])
_require = ang._require


def assess(values):
    """Earliest stable suffix relative to the largest finite calculation."""
    v = np.asarray(values,float)
    _require(v.ndim==1 and v.size>=3 and np.isfinite(v).all() and (v>0.).all(),
             'bad angular values')
    errors = abs(v/v[-1]-1.)
    tail = float(max(errors[-3:]))
    envelope = np.maximum.accumulate(errors[::-1])[::-1]
    stable = int(LOW+np.argmax(envelope<=STABLE)) if tail<=TAIL else None
    return dict(stable_from=stable,tail_error=tail)


def _reference(lib,atom,energies,env,radius):
    k,t,d = fc.match(lib,atom,energies,radius,6,field=env.field if env is not None else None)
    geometry = scattering.geometry(atom.Z,2)
    rows = []
    for cutoff in SCOPE['reference_cutoffs']:
        op = scattering.Cluster(*geometry,cutoff)
        rows.append(op.strength(k,{j:t[j] for j in op.channels},d)/fc.single(d))
    return np.array(rows).T


def _rows(lib,atom,solver,env):
    radius = env.radius if env is not None else ang.atom_radius(atom.Z)
    mu = env.mu*fc.HARTREE_EV if env is not None else 0.
    # Retain the original radial-step limit even when sampling only 10 points.
    energies = np.r_[OFFSET,MESH_MAX]+mu
    k,t,d = ang.match(lib,atom,energies,TOP,env)
    single = fc.single(d)
    ref = _reference(lib,atom,energies,env,radius)
    rows = []
    for i,x in enumerate(OFFSET):
        result = solver.solve(k[i], {j:v[i] for j,v in t.items()}, {j:v[i] for j,v in d.items()})
        v = result['values']/single[i]
        rows.append(dict(offset_eV=x,kinetic_eV=float(energies[i]),kR=float(k[i]*radius),
                         single=float(single[i]),relative_strengths=v.tolist(),
                         reference_ratios=ref[i].tolist(),
                         max_flux_error=float(max(result['flux'])),
                         max_solve_residual=float(max(result['residual'])),**assess(v)))
    return rows


def run():
    cases = {}
    with spinor.build_kernel() as lib:
        for el,z in ELEMENTS.items():
            atom = rel_atom.solve(z,intervals=SCOPE['atom_intervals'],tol=1.e-10)
            env = metal.cell(atom)
            op = ang.Shells(z,TOP)
            cases[el] = dict(mu_eV=float(env.mu*fc.HARTREE_EV),sphere_bohr=env.radius,
                             sector_sizes=[len(s.l) for s in op.sectors],
                             atom=_rows(lib,atom,op,None),metal=_rows(lib,atom,op,env))
    report = dict(SCOPE,cases=cases)
    verify(report)
    return report


def verify(report):
    """Check declared grids, physical energies, numerical controls and every label.

    Does not perform a new SCF or claim experimental agreement. Recompute with run().
    """
    _require(set(report)==set(SCOPE)|{'cases'} and set(report['cases'])==set(ELEMENTS)
             and all(type(report[k]) is type(v) and report[k]==v for k,v in SCOPE.items()),
             'different angular protocol')
    saved = Path(__file__).resolve().parents[1]/'results/metal.json'
    ref = json.loads(saved.read_text())['physics']
    for el,z in ELEMENTS.items():
        case = report['cases'][el]
        _require(set(case)=={'atom','metal','mu_eV','sphere_bohr','sector_sizes'}
                 and abs(case['mu_eV']-ref[el]['mu_eV'])<1.e-7
                 and abs(case['sphere_bohr']-ref[el]['sphere_bohr'])<1.e-10
                 and abs(case['sphere_bohr']-ang.atom_radius(z))<1.e-9
                 and len(case['sector_sizes'])==2
                 and all(type(x) is int and x>0 for x in case['sector_sizes']),
                 'invalid metal reference')
        for kind in ('atom','metal'):
            mu = case['mu_eV'] if kind=='metal' else 0.
            r = case['sphere_bohr'] if kind=='metal' else ang.atom_radius(z)
            _require(len(case[kind])==len(OFFSET),'missing energy')
            for row,x in zip(case[kind],OFFSET):
                e = (x+mu)/fc.HARTREE_EV
                k = np.sqrt(e*(2+e/rel_atom.NIST_C**2))
                v = np.asarray(row['relative_strengths'])
                reference = np.asarray(row['reference_ratios'])
                _require(set(row)=={'offset_eV','kinetic_eV','kR','single','relative_strengths',
                         'reference_ratios','max_flux_error','max_solve_residual',
                         'stable_from','tail_error'}
                         and row['offset_eV']==x and abs(row['kinetic_eV']-x-mu)<1.e-10
                         and abs(row['kR']-k*r)<1.e-10 and np.isfinite(row['single'])
                         and row['single']>0. and v.shape==(TOP-LOW+1,)
                         and reference.shape==(4,) and (reference>0.).all()
                         and max(abs(v[:4]/reference-1.))<2.e-8
                         and 0.<=row['max_flux_error']<1.e-8
                         and 0.<=row['max_solve_residual']<1.e-8,
                         'invalid angular result')
                status = assess(v)
                _require(status['stable_from']==row['stable_from']
                         and abs(status['tail_error']-row['tail_error'])<1.e-13,
                         'invalid convergence claim')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path)
    args = parser.parse_args()
    text = json.dumps(run(),allow_nan=False,indent=2)+'\n'
    if args.output:
        with args.output.open('x') as stream:
            stream.write(text)
    else:
        print(text,end='')
