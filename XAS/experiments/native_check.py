"""Build the C++17 kernel in a temporary directory and cross-check the C ABI."""
from contextlib import contextmanager
import ctypes as ct
from pathlib import Path
import json
import os
import subprocess
import sys
import tempfile

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from src.embedding import make_model, outgoing_reference


def _pairs(x):
    x = np.asarray(x, dtype=np.complex128)
    return np.stack((x.real, x.imag), axis=-1).ravel()


def pack_model(m):
    """Encode explicit real and imaginary components. No compiler ABI assumptions."""
    return np.concatenate((m.centers, m.hoppings, _pairs(m.modes),
                           _pairs(np.stack((m.onsite, m.links), axis=1))))


class KernelError(ValueError):
    def __init__(self, status):
        self.status = int(status)
        message = {1: 'invalid C buffer shape', 2: 'invalid model',
                   3: 'retarded energy with Im z > 0 required',
                   4: 'ill-conditioned or nonfinite pivot'}
        super().__init__(message.get(status, 'unknown kernel status'))


class Kernel:
    def __init__(self, library):
        self.library = ct.CDLL(str(library))
        self.fn = self.library.xas_embed2_v1
        buffer = np.ctypeslib.ndpointer(dtype=np.float64, ndim=1,
                                        flags=('C_CONTIGUOUS', 'ALIGNED'))
        self.fn.argtypes = [buffer, ct.c_size_t] * 3
        self.fn.restype = ct.c_int

    def raw(self, params, energies, output_len=None):
        x, z = (np.require(a, dtype=np.float64, requirements=['C', 'A']).ravel()
                for a in (params, energies))
        out = np.empty(4 * len(z) if output_len is None else output_len, dtype=np.float64)
        status = self.fn(x, len(x), z, len(z), out, len(out))
        if status:
            # A later pivot can fail after an earlier energy was already returned.
            # Never expose any partial output from a rejected batch.
            raise KernelError(status)
        return out

    def solve(self, model, energies):
        out = self.raw(pack_model(model), _pairs(energies)).reshape(-1, 2, 2, 2)
        return out[..., 0] + 1j*out[..., 1]


@contextmanager
def native_kernel():
    # The local workspace keeps compiler scratch files under its own build tree.
    scratch = ROOT.parent.parent / 'platform' / '.build' / 'tmp'
    with tempfile.TemporaryDirectory(dir=scratch if scratch.is_dir() else None) as temp:
        darwin = sys.platform == 'darwin'
        output = Path(temp) / ('embedding.dylib' if darwin else 'embedding.so')
        flags = ['-O2', '-std=c++17', '-fPIC', '-Wall', '-Wextra', '-pedantic',
                 '-fno-fast-math', '-ffp-contract=off', '-dynamiclib' if darwin else '-shared']
        subprocess.run(['c++', *flags, str(ROOT / 'native/embedding.cpp'),
                        '-o', str(output)], check=True,
                       env={**os.environ, 'TMPDIR': temp}, cwd=temp)
        yield Kernel(output)


def native_report(kernel):
    m = make_model()
    energies = np.linspace(-3., 3., 241)
    etas = [0.003, 0.07]
    zs = np.concatenate([energies + 1j*eta for eta in etas])
    native = kernel.solve(m, zs)
    reference = np.stack([outgoing_reference(z, m) for z in zs])
    err = float(np.max(np.abs(native-reference)))
    loss = (native.conj().transpose(0, 2, 1) - native)/(2j)
    min_loss = float(np.linalg.eigvalsh(loss).min())
    x = pack_model(m)
    damaged, singular = x.copy(), x.copy()
    damaged[13] = 0.1  # Imaginary entry on onsite diagonal.
    singular[12:20] = _pairs(np.ones((2, 2)))
    singular[20:28] = 0.
    rejected = {}
    for name, data, grid, expected in [
        ('bad_length', x[:-1], [0., 0.01], 1),
        ('nonhermitian_site', damaged, [0., 0.01], 2),
        ('negative_imaginary_energy', x, [0., -0.01], 3),
        ('ill_conditioned_pivot', singular, [1., 0.1, 0., 1e-18], 4),
    ]:
        try:
            kernel.raw(data, grid)
        except KernelError as exc:
            rejected[name] = exc.status == expected
        else:
            rejected[name] = False
    return {'schema': 'xas-embedding-native/1', 'abi': 'xas_embed2_v1',
            'grid': {'energy_min': -3., 'energy_max': 3., 'count': len(energies),
                     'etas': etas, 'matrix_count': len(zs)},
            'reference': 'Python outgoing Bloch-mode matching',
            'eligible_for_material_ranking': False,
            'max_abs_element_error': err, 'limit': 1e-9,
            'min_loss_eigenvalue': min_loss, 'floor': -1e-11,
            'correct_rejections': rejected,
            'passed': err <= 1e-9 and min_loss >= -1e-11 and all(rejected.values())}


if __name__ == '__main__':
    with native_kernel() as lib:
        result = native_report(lib)
    print(json.dumps(result, allow_nan=False, indent=2))
    raise SystemExit(0 if result['passed'] else 1)
