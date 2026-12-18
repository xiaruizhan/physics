"""Independent complex128 LU oracle for the C++ embedding solver."""
import ctypes as ct
import numpy as np
from pathlib import Path
lib=ct.CDLL(str(Path(__file__).resolve().parents[1]/".build/solver.dylib"))
f=lib.ofp_schur_
ip=ct.POINTER(ct.c_int)
ptr=ct.c_void_p
f.argtypes=[ip,ip,ip,ip,ip,ptr,ptr,ptr,ptr,ip]
f.restype=None
def run(g,t,p):
    n=len(t)
    stride=n+4
    gm=np.zeros((stride,stride),dtype=np.complex64,order="F")
    gm[:n,:n]=g
    base=np.eye(n)-g*t
    mm=gm.copy(order="F")
    mm[:n,:n]=base
    out=np.zeros((p+2,p),dtype=np.complex64,order='F')
    tt=np.zeros((2,n),dtype=np.complex64,order='F')
    tt[0]=t
    info=ct.c_int()
    f(*map(ct.c_int,[n,p,stride,2,p+2]),gm.ctypes.data,tt.ctypes.data,mm.ctypes.data,out.ctypes.data,info)
    if not info.value:
        np.testing.assert_allclose(out[:p],np.linalg.solve(base,g[:,:p])[:p],rtol=4e-5,atol=2e-6)
    return info.value
rng=np.random.default_rng(17)
for n,p in [(12,4),(73,9),(247,16)]:
    for _ in range(4):
        g=(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))*.025
        t=rng.normal(size=n)+1j*rng.normal(size=n)
        assert not run(g,t,p)
assert run(np.eye(4),np.ones(4),2)!=0
print('12 dense comparisons and singular block passed')
