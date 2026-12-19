"""Fixed-charge K- and L-hole configurations in the spherical Dirac atom.

The coordinate t moves the hole from K to a named L shell. All calculations
use Z-1 electrons. No measured energy enters the Hamiltonian.
"""
from dataclasses import replace

from . import atom, promotion, rel_atom as ra


ELEMENTS = {'Ti':22, 'Fe':26, 'Cu':29, 'Zr':40, 'Nb':41, 'Pd':46}
SHELLS = {'K':'1s1/2', 'L2':'2p1/2', 'L3':'2p3/2'}


def occupations(z, shell, fraction):
    """Build the expected configuration from the neutral nl electron numbers."""
    occ = {}
    for l, shells in enumerate(atom.CONFIGURATIONS[z]):
        for n, total in enumerate(shells, l+1):
            prefix = str(n)+'spd'[l]
            low = total*l/(2*l+1)
            if l:
                occ[prefix+str(2*l-1)+'/2'] = low
            occ[prefix+str(2*l+1)+'/2'] = total-low
    if shell != 'neutral':
        occ['1s1/2'] -= 1.-fraction
        occ[SHELLS[shell]] -= fraction
    return occ


def solve(z, shell, *, fraction=1., intervals=2400, maxiter=80):
    """Return the converged ion. RelAtom.core_hole counts only the 1s vacancy."""
    if (type(z) is not int or z not in ELEMENTS.values() or shell not in SHELLS
            or type(fraction) not in (float, int) or not 0. <= fraction <= 1.
            or (shell == 'K' and fraction != 1.)
            or type(maxiter) is not int or maxiter < 1):
        raise ValueError('invalid atom, hole, population or iteration limit')
    grid = ra._Grid(z, intervals, 1.e-9, 48., ra.NIST_C)
    # Only the starting guess uses the ionic 1s-vacancy potential.
    screened, states = ra._initialize(grid, 1., 'average')
    if shell != 'K':
        for key, delta in [('1s1/2', fraction), (SHELLS[shell], -fraction)]:
            n, k, occ, seed = states[key]
            states[key] = n, k, occ+delta, seed
    a = promotion._iterate(grid, screened, states, 1.e-10, maxiter)
    # The attachment solver labels every result as a K hole. Remove that
    # convention for full or partial L holes and check all spectator shells.
    a = replace(a, core_hole=2.-a.occupations['1s1/2'])
    if (a.occupations != occupations(z, shell, fraction)
            or abs(a.charges.sum()-(z-1)) > 1.e-7
            or a.orthogonality_error > 1.e-7
            or (a.kappa['1s1/2'], a.kappa['2p1/2'], a.kappa['2p3/2']) != (-1, 1, -2)):
        raise ArithmeticError('incorrect single-hole state')
    return a
