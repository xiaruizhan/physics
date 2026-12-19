"""Projected radial Coulomb resolvent in a finite box, with an optional LAPACK control."""
from __future__ import annotations

from contextlib import contextmanager
import ctypes as ct
from dataclasses import dataclass
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import numpy as np


@dataclass(frozen=True)
class RadialResult:
    response: np.ndarray
    ground_energy: float
    p2_energy: float
    line_strength: float
    trk_sum: float
    trk_residual: float
    norm_error: float
    eigen_residual: float


class RadialKernel:
    def __init__(self, library, flags, backends):
        self.library = ct.CDLL(str(library))
        self.flags = flags
        self.backends = backends
        self.fn = self.library.xas_radial_v1
        buffer = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1,
                                        flags=('C_CONTIGUOUS', 'ALIGNED'))
        self.fn.argtypes = [ct.c_int, ct.c_double, ct.c_double, ct.c_int] + [buffer, ct.c_size_t]*3
        self.fn.restype = ct.c_int

    def solve(self, photon_energy, n_points=799, rmax=60., z=1., backend='projected'):
        """Complex retarded G, a0²/Eh. Input photon energies include +i eta in Eh."""
        if (isinstance(n_points, bool) or not isinstance(n_points, (int, np.integer))
                or not 8 <= n_points <= np.iinfo(np.int32).max):
            raise ValueError('expected an integer number of interior points >= 8')
        energies = np.require(photon_energy, dtype=np.complex128, requirements=['C', 'A'])
        if energies.ndim != 1 or not len(energies):
            raise ValueError('expected a nonempty one-dimensional energy grid')
        mode = self.backends.index(backend)
        arg = energies.view(np.float64)
        out = np.empty_like(arg)
        stats = np.empty(7)
        status = self.fn(n_points, rmax, z, mode, arg, arg.size, out, out.size, stats, stats.size)
        if status:
            message = {1: 'invalid grid or Coulomb parameters', 2: 'finite Im omega > 0 required',
                       3: 'eigenpair did not converge', 4: 'tridiagonal LAPACK failure',
                       5: 'unknown backend', 6: 'nonfinite or nonretarded output',
                       7: 'native allocation failed'}
            raise ValueError(message[status])
        return RadialResult(out.view(np.complex128), *stats.tolist())


@contextmanager
def radial_kernel():
    """Build C++17 in an isolated directory, keeping native binaries out of the repository."""
    root = Path(__file__).resolve().parents[1]
    scratch = root.parent.parent / 'platform' / '.build' / 'tmp'
    with tempfile.TemporaryDirectory(dir=scratch if scratch.is_dir() else None) as temp:
        darwin = sys.platform == 'darwin'
        output = Path(temp) / ('radial.dylib' if darwin else 'radial.so')
        flags = ['-O3', '-std=c++17', '-fPIC', '-Wall', '-Wextra', '-pedantic',
                 '-fno-fast-math', '-ffp-contract=off', '-dynamiclib' if darwin else '-shared']
        backends = ('projected',)
        if darwin:
            flags += ['-DRADIAL_ACCELERATE', '-framework', 'Accelerate']
            backends += ('accelerate_zgtsv',)
        subprocess.run(['c++', *flags, str(root/'native/radial.cpp'), '-o', str(output)],
                       check=True, env={**os.environ, 'TMPDIR': temp}, cwd=temp)
        yield RadialKernel(output, flags, backends)
