"""One changed absorber in a fixed elastic two-shell environment.

Schur elimination shares the host return operator between candidate centers.
Everything is computed at the same exterior wave number and in the same
spinor convention. Site 0 is the only source.
"""
import numpy as np
from scipy.linalg.lapack import zgetrf, zgetrs

from . import angular_shell as ang, projected_shell as ps, scattering as sc

_require = ang._require


def _validate(table,keys,shape,elastic):
    _require(isinstance(table,dict) and keys<=set(table)
             and all(np.shape(v)==shape and np.isfinite(v).all() for v in table.values()),
             'incomplete or nonfinite partial-wave data')
    out = {j:np.asarray(v,complex) for j,v in table.items()}
    if elastic:
        _require(all(max(abs(abs(1.+2*v)-1.))<1.e-10 for v in out.values()),
                 'nonelastic scattering in lossless model')
    else:
        _require(set(table)==keys and (abs(out[1])+abs(out[-2])>0.).all(),'empty dipole source')
    return out


class _Block:
    """A site subset closed under Clebsch-Gordan spin flips."""
    def __init__(self,sector,index):
        self.l = sector.l[index]
        self.diag = sector.diag[index]
        self.off = sector.off[index]
        self.source = sector.source[index]
        self.flip = np.searchsorted(index,sector.flip[index])
        _require(max(self.flip)<len(index) and np.array_equal(index[self.flip],sector.flip[index]),
                 'incomplete spin pair')

    def coefficients(self,t,ids,L):
        up = np.stack([t[-j-1][ids] for j in range(L+1)],axis=1)[:,self.l]
        lo = np.stack([np.zeros(len(ids))]+[t[j][ids] for j in range(1,L+1)],axis=1)[:,self.l]
        return (lo+(up-lo)*self.diag)[:,:,None], ((up-lo)*self.off)[:,:,None]

    def drive(self,d,ids):
        # The only nonzero source rows are central l=1. Preserve both
        # complex radial phases and their spin-orbit interference.
        up,lo = d[-2][ids,None,None],d[1][ids,None,None]
        plus = self.diag[:,None]*self.source+self.off[:,None]*self.source[self.flip]
        return lo*self.source+(up-lo)*plus


def _return_map(H,host,center,flip,a,b):
    """Eliminate Xh. B maps a central outgoing field into all host outputs."""
    # Form T_h H_h* using two nonzero entries per spinor row. Split
    # off center columns to construct the multi-right-hand-side solve.
    TH = H[host]
    TH *= a
    TH += b*H[host[flip]]
    A = -TH[:,host]
    A[np.diag_indices(len(A))] += 1.
    lu,piv,info = zgetrf(A,overwrite_a=True)
    _require(info==0,'singular environment')
    B,info = zgetrs(lu,piv,TH[:,center],overwrite_b=True)
    _require(info==0 and np.isfinite(B).all(),'host return solve failed')
    # H_cc vanishes, as there is no self translation.
    R = H[np.ix_(center,host)]@B
    return B,R


def _at_energy(H,hidx,cidx,h,c,ha,hb,candidates,i):
    B,R = _return_map(H,hidx,cidx,h.flip,ha,hb)
    X = np.empty((len(H),len(candidates)*c.source.shape[1]),complex)
    inputs = []
    for j,(a,b,S) in enumerate(candidates):
        resp = np.eye(len(cidx))-a[i]*R-b[i]*R[c.flip]
        local = np.linalg.solve(resp,S[i])
        sl = slice(j*local.shape[1],(j+1)*local.shape[1])
        X[cidx,sl] = local
        inputs.append((a[i],b[i],S[i],sl))
    X[hidx] = B@X[cidx]
    # Audit the full equations, including the host rows eliminated above.
    Y = H@X
    host = Y[hidx]
    host_residual = X[hidx]-ha*host-hb*host[h.flip]
    checks = []
    for a,b,S,sl in inputs:
        y = Y[cidx,sl]
        z = a*y+b*y[c.flip]
        central_residual = X[cidx,sl]-S-z
        norm = np.linalg.norm(X[:,sl])
        err = np.hypot(np.linalg.norm(central_residual),np.linalg.norm(host_residual[:,sl]))
        # With vanishing p3/2 drive the sector |M|=3/2 is exactly dark.
        residual = err/norm if norm else (0. if err==0. else np.inf)
        local = np.vdot(S,S+y+2*z).real
        full = np.vdot(X[:,sl],X[:,sl]+Y[:,sl]).real
        checks.append((local,abs(local-full),residual))
    return np.asarray(checks)


class Solver:
    """Replace only the central t and d on the Nb or Zr two-shell lattice.

    Input k, t and d follow angular_shell.match. Host and all centers must
    share the same exterior potential zero, radius and energy grid. A single
    solve accepts multiple centers, e.g. {'neutral':(th,dh),'hole':(tc,dc)}.
    No returned amplitudes or measured data are cached between calls.
    """
    def __init__(self,z,top):
        self.model = ps.Solver(z,top)
        self.mem = self.model.mem
        self.top = top
        r,_ = sc.geometry(z,2)
        n = 4 if z==41 else 3
        orbits = ang._orbits(r,n)
        self.center = []
        # Recover the site index in exactly the same symmetry bases as the
        # geometry. Never infer the center from the nonzero (dipole) rows:
        # higher and lower central partial waves must also scatter.
        sectors = [(3,1,[(1,1)]),(1,-1,[(0,1),(1,-1)])]
        for projected,args in zip(self.model.sectors,sectors,strict=True):
            s = ang._Sector(orbits,n,top,*args)
            _require(np.array_equal(s.l,projected.l) and np.array_equal(s.source,projected.source)
                     and np.array_equal(s.plus.diagonal(),projected.diag),'changed sector order')
            mask = np.zeros(len(s.l),bool)
            for spin in (-1,1):
                mask[s.orbit[0,spin][0]] = True
            _require(not projected.source[~mask].any(),'source outside absorber')
            self.center.append(mask)

    def solve(self,k,t_host,centers,levels):
        """Per center return absolute strengths, flux mismatch, solve residual."""
        k,levels = np.asarray(k,float),np.asarray(levels)
        _require(k.ndim==1 and k.size and np.isfinite(k).all() and (k>0.).all()
                 and levels.shape==k.shape and np.issubdtype(levels.dtype,np.integer)
                 and min(levels)>=3 and max(levels)<=self.top,'invalid momenta or cutoffs')
        _require(isinstance(centers,dict) and centers and all(
            isinstance(pair,(tuple,list)) and len(pair)==2 for pair in centers.values()),
            'each center requires (t,d)')
        keys = set(range(-self.top-1,0))|set(range(1,self.top+1))
        host = _validate(t_host,keys,k.shape,True)
        variants = [(_validate(t,keys,k.shape,True),_validate(d,{1,-2},k.shape,False))
                    for t,d in centers.values()]
        wave = sc._h(np.arange(2*self.top+1),k[:,None,None]*self.model.distances[:,None])
        out = np.empty((2,len(k),len(variants),3))
        for L in np.unique(levels):
            keep = np.flatnonzero(levels==L)
            for j,s in enumerate(self.model.sectors):
                n = int(np.searchsorted(s.l,L,side='right'))
                mask = self.center[j][:n]
                hidx,cidx = np.flatnonzero(~mask),np.flatnonzero(mask)
                h,c = _Block(s,hidx),_Block(s,cidx)
                batch = max(1,min(64,2_000_000//(n*n)))
                for start in range(0,len(keep),batch):
                    ids = keep[start:start+batch]
                    ha,hb = h.coefficients(host,ids,L)
                    candidates = [(*c.coefficients(t,ids,L),c.drive(d,ids)) for t,d in variants]
                    for i,H in enumerate(s.matrices(wave[ids],n,L)):
                        out[j,ids[i]] = _at_energy(H,hidx,cidx,h,c,ha[i],hb[i],candidates,i)
        _require(np.isfinite(out).all(),'nonfinite center response')
        results = {}
        for i,key in enumerate(centers):
            values = out[:,:,i,0].sum(axis=0)/3.
            _require(min(values)>0.,'nonpositive center strength')
            flux = out[:,:,i,1].sum(axis=0)/(3.*values)
            residual = out[:,:,i,2].max(axis=0)
            _require(max(flux)<1.e-8 and max(residual)<1.e-8,'failed flux or full residual')
            results[key] = dict(values=values,flux=flux,residual=residual)
        return results
