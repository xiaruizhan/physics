"""Reproduce K-shell cross sections, analytic controls and a grid convergence check."""
import argparse
import json
from pathlib import Path
import numpy as np

from src import atom
from src.atomic_photo import HARTREE_EV, photoionization, mass_attenuation
from src.continuum import cross_section, stobbe
from experiments.foils_check import TABLE, NIST


# Isolated-atom comparators. Each row is read from *BLOCK:K, not *BLOCK:TOTAL.
# Atomic weight (CIAAW), Kissel energy (keV), K cross section (barns/electron),
# block header and data lines of the pinned text file. No data here enter the potential.
SHELL = {
    'Fe': (55.845, 8., 12357.5, 690, 756),
    'Ti': (47.867, 6., 15170.1, 606, 670),
    'Cu': (63.546, 10., 9876.89, 554, 619),
    'Nb': (92.90637, 20., 5022.38, 683, 745),
}
KISSEL = ('https://github.com/tschoonj/xraylib/blob/'
          '17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/')


def controls():
    r = np.arange(1,4801)*.01
    u = 2*r*np.exp(-r)
    result = {}
    for name, ks in [('hydrogen',[.6,1.,2.,3.]), ('free',[.03,.3,.75,1.,2.,4.])]:
        k = np.array(ks)
        charge = 1 if name == 'hydrogen' else 0
        f = stobbe(k) if charge else 512*k**3/(3*np.pi*(1+k*k)**5)
        s = photoionization(r,-charge/r,u,-.5,.5*(1+k*k)*HARTREE_EV,
                            occupation=1,tail_charge=charge)
        result[name] = dict(momentum_au=ks, sigma_Mb=s.sigma_Mb.tolist(),
                            maximum_relative_error=float(np.max(np.abs(s.sigma_Mb/cross_section(f)-1))),
                            maximum_fit_residual=float(s.fit_residual.max()))
    return result


def projected(a, energy, step=None):
    if not a.converged or a.occupations['1s'] != 2:
        raise ValueError('requires a converged ground state with a filled 1s shell')
    return photoionization(a.r, a.v, a.u1s, a.eps_1s, energy, step=step)


def compare(name):
    m, keV, per_electron, block, line = SHELL[name]
    z, _, e, coeff = TABLE[name]
    if e[-1] != 1000*keV:
        raise ValueError('energy mismatch between independent references')
    # The K threshold in the NIST table is just another requested energy.
    # No shift is applied to our calculated threshold or continuum.
    photon = np.array([e[1]-50, e[1], e[1]+50, e[-1]])
    ground = atom.solve(z, model='lda', n=2400, rmax=40.)
    s = projected(ground, photon)
    fine = projected(ground, photon, s.step/2)
    enlarged = projected(atom.solve(z, model='lda', n=3600, rmax=50.), photon)
    if not (s.open_channel.all() and fine.open_channel.all() and enlarged.open_channel.all()):
        raise ValueError('convergence comparison requires open channels')
    anchor = float(s.sigma_Mb[-1])
    kissel = 2*per_electron*1.e-6
    return dict(
        Z=z, molar_mass_g_mol=m, threshold_eV=s.threshold_eV,
        nist_K_table_eV=e[1], threshold_minus_table_eV=s.threshold_eV-e[1],
        photon_eV=photon.tolist(), K_sigma_Mb=s.sigma_Mb.tolist(),
        anchor=dict(photon_eV=e[-1], K_mass_cm2_g=float(mass_attenuation(anchor,m)),
                    nist_total_cm2_g=coeff[-1], nist=NIST+f'ElemTab/z{z}.html',
                    kissel_K_barns_per_electron=per_electron, kissel_K_Mb_per_atom=kissel,
                    kissel=KISSEL+f'{z:03d}_pe0sl#L{block}-L{line}',
                    K_relative_difference_to_kissel=anchor/kissel-1),
        numerical=dict(continuum_step_bohr=s.step, maximum_tail_rV=s.tail_error,
                       maximum_fit_residual=float(s.fit_residual.max()),
                       half_step_max_relative_change=float(np.max(np.abs(fine.sigma_Mb/s.sigma_Mb-1))),
                       larger_atom_max_relative_change=float(np.max(np.abs(enlarged.sigma_Mb/s.sigma_Mb-1))),
                       larger_atom_threshold_change_eV=enlarged.threshold_eV-s.threshold_eV))


def run():
    checks = controls()
    materials = {name:compare(name) for name in SHELL}
    return dict(scope='Isolated neutral spherical atoms. LDA, no hole. K channel only.',
                total_attenuation=False, independent_experiment=False, target_fit=False,
                grid=dict(atom_n=2400, radius_bohr=40., larger_n=3600, larger_radius_bohr=50.),
                analytic=checks, atoms=materials,
                passed=all(item['maximum_relative_error'] < 2.e-6 for item in checks.values())
                and all(v['numerical']['half_step_max_relative_change'] < 1.e-4
                        and v['numerical']['larger_atom_max_relative_change'] < 1.e-3
                        and abs(v['numerical']['larger_atom_threshold_change_eV']) < 1.
                        for v in materials.values()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='replace the derived JSON in results')
    args = parser.parse_args()
    report = run()
    output = json.dumps(report, indent=2, allow_nan=False)+'\n'
    if args.write:
        (Path(__file__).resolve().parents[1]/'results'/'atomic_photo.json').write_text(output)
    else:
        print(output, end='')
