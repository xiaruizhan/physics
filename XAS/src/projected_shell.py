"""Single-cutoff double-precision elastic solve on two shells of Nb or Zr.

The caller chooses one orbital cutoff per energy. Precontract all static
geometry in complex m. Store only parity-allowed blocks. No interpolation,
intensity input, learned parameters, or cross-run cache.
"""
import numpy as np
from scipy.linalg.lapack import zgetrf, zgetrs
from scipy.special import sph_harm_y

from . import angular_shell as ang, scattering as sc

_require = ang._require


def _gaunt(top):
    """Real Gaunt factors for complex harmonics normalized under dOmega/(4 pi).

    Azimuthal integration fixes M=m_i-m_j. The remaining product is a
    polynomial of degree <= 4*top in cos(theta). Zero forbidden terms before
    multiplying by the irregular Hankel waves.
    """
    z,w = np.polynomial.legendre.leggauss(2*top+1)
    l = sc.degrees(2*top)
    m = np.arange(len(l))-l*(l+1)
    Y = np.sqrt(4*np.pi)*sph_harm_y(l,m,np.arccos(z)[:,None],0.).real
    n = (top+1)**2
    a,b = l[:n,None],l[None,:n]
    M = m[:n,None]-m[None,:n]
    G = np.zeros((2*top+1,n,n))
    for p in range(2*top+1):
        i,j = np.nonzero((abs(M)<=p)&(abs(a-b)<=p)&(p<=a+b)&((p+a-b)%2==0))
        sign = (-1.)**((p+l[i]-l[j])//2)
        G[p,i,j] = sign*np.einsum('ri,ri,ri,r->i',Y[:,i],Y[:,j],Y[:,p*(p+1)+M[i,j]],.5*w)
    return G


def _distance_index(distances,x):
    # Symmetry images agree to geometric roundoff. Use one actual distance,
    # not a rounded distance in the subsequent wave equation.
    for i,y in enumerate(distances):
        if abs(x-y)<1.e-11:
            return i
    distances.append(float(x))
    return len(distances)-1


class _Sector:
    def __init__(self,sector,orbits,r,top,G,distances):
        self.l = sector.l
        self.source = sector.source
        # Each Clebsch-Gordan row has its own coefficient and at most
        # one spin-flipped partner with the same total magnetic projection.
        self.diag = sector.plus.diagonal()
        P = sector.plus.tocoo()
        off = P.row!=P.col
        self.flip = np.arange(len(self.l))
        self.flip[P.row[off]] = P.col[off]
        self.off = np.zeros(len(self.l))
        self.off[P.row[off]] = P.data[off]
        l = sc.degrees(2*top)
        m = np.arange(len(l))-l*(l+1)
        self.blocks = []
        for i,_,_ in orbits:
            for j,images,_ in orbits:
                sites = [b for b in images if b!=i]
                if not sites:
                    continue
                R = r[i]-r[sites]
                radius = np.linalg.norm(R,axis=1)
                theta = np.arccos(np.clip(R[:,2]/radius,-1.,1.))[:,None]
                phi = np.arctan2(R[:,1],R[:,0])[:,None]
                Y = np.sqrt(4*np.pi)*sph_harm_y(l,m,theta,phi).conj()
                ids = [_distance_index(distances,x) for x in radius]
                ds = np.unique(ids)
                for spin in (-1,1):
                    u,a,ori = sector.orbit[i,spin]
                    v,b,src = sector.orbit[j,spin]
                    for left in (0,1):
                        take = self.l[u]%2==left
                        row,A = u[take],a[take]
                        for right in (0,1):
                            keep = self.l[v]%2==right
                            col,B = v[keep],b[keep]
                            if not len(row) or not len(col):
                                continue
                            parity = left^right
                            p = np.arange(parity,2*top+1,2)
                            M = m[A,None]-m[None,B]
                            # Forbidden M are zero in G. Give their index a
                            # safe placeholder before the vectorized gather.
                            idx = np.where(abs(M)<=p[:,None,None],(p*(p+1))[:,None,None]+M,0)
                            C = np.zeros((len(ds),len(p),len(row),len(col)),complex)
                            for wave,site,h in zip(Y,sites,ids):
                                C[np.searchsorted(ds,h)] += wave[idx]*src[site][keep]
                            C *= G[parity::2,A[:,None],B]*np.sqrt(len(ori)/len(src))
                            self.blocks.append((row,col,ds,parity,C))
        self.mem = sum(C.nbytes for *_,C in self.blocks)

    def matrices(self,h,n,L):
        """Batch contractions over distance and order at one common cutoff."""
        H = np.zeros((len(h),n,n),complex)
        for row,col,ds,parity,C in self.blocks:
            a,b = np.searchsorted(row,n),np.searchsorted(col,n)
            if a and b:
                basis = h[:,ds,parity:2*L+1:2]
                terms = C[:,:basis.shape[-1],:a,:b]
                vals = basis.reshape(len(h),-1) @ terms.reshape(-1,a*b)
                H[:,row[:a,None],col[:b]] = vals.reshape(len(h),a,b)
        return H

    def solve(self,h,t,d,ids,L):
        n = int(np.searchsorted(self.l,L,side='right'))
        l = self.l[:n]
        f = self.flip[:n]
        D = self.source[:n]
        p = np.stack([t[-j-1][ids] for j in range(L+1)],axis=1)[:,l]
        m = np.stack([np.zeros(len(ids))]+[t[j][ids] for j in range(1,L+1)],axis=1)[:,l]
        diag = (m+(p-m)*self.diag[:n])[:,:,None]
        flip = ((p-m)*self.off[:n])[:,:,None]
        up,down = d[-2][ids,None,None],d[1][ids,None,None]
        source = down*D+(up-down)*(self.diag[:n,None]*D+self.off[:n,None]*D[f])
        checks = []
        for H,S,a,b in zip(self.matrices(h,n,L),source,diag,flip):
            # Direct equation (I-TH)X=S. Transpose the C-contiguous input
            # as a view for LAPACK, then solve the transposed factorization.
            A = -H[f]
            A *= b
            A -= a*H
            A[np.diag_indices(n)] += 1.
            lu,piv,info = zgetrf(A.T,overwrite_a=True)
            _require(info==0,'singular elastic system')
            X,info = zgetrs(lu,piv,S,trans=1)
            _require(info==0,'failed elastic solve')
            Y = H@X
            Z = a*Y+b*Y[f]
            residual = ang.sector_residual(np.linalg.norm(X-S-Z),np.linalg.norm(X))
            local = np.vdot(S,S+Y+2*Z).real
            total = np.vdot(X,X+Y).real
            checks.append((local,abs(local-total),residual))
        return np.array(checks).T


class Solver:
    """Fixed geometry, per-energy integer cutoffs in [3, top], top <= 12.

    For low momentum and large angular order use angular_shell.Shells,
    which balances the translation with the square roots of t. This direct
    route targets the metal continuum. Reject inaccurate solves.
    """
    def __init__(self,z,top):
        _require(z in sc.LATTICE and type(top) is int and 3<=top<=12,'invalid projected cluster')
        r,_ = sc.geometry(z,2)
        n = 4 if z==41 else 3
        orbits = ang._orbits(r,n)
        G = _gaunt(top)
        ds = []
        self.sectors = []
        for M2,eta,sources in [(3,1,[(1,1)]),(1,-1,[(0,1),(1,-1)])]:
            sector = ang._Sector(orbits,n,top,M2,eta,sources)
            self.sectors.append(_Sector(sector,orbits,r,top,G,ds))
        self.mem = sum(s.mem for s in self.sectors)
        self.distances = np.array(ds)
        self.top = top

    def solve(self,k,t,d,levels):
        """Return unbroadened strengths, flux mismatch and residual in input order."""
        k,levels = np.asarray(k,float),np.asarray(levels)
        _require(k.ndim==1 and k.size and np.isfinite(k).all() and (k>0.).all()
                 and levels.shape==k.shape and np.issubdtype(levels.dtype,np.integer)
                 and min(levels)>=3 and max(levels)<=self.top,'invalid momenta or cutoffs')
        channels = set(range(-self.top-1,0))|set(range(1,self.top+1))
        _require(channels<=set(t) and set(d)=={1,-2}
                 and all(np.shape(v)==k.shape and np.isfinite(v).all()
                         for v in [*t.values(),*d.values()]),'incomplete channel arrays')
        t = {j:np.asarray(v,complex) for j,v in t.items()}
        d = {j:np.asarray(v,complex) for j,v in d.items()}
        _require(all(np.max(abs(abs(1.+2*v)-1.))<1.e-10 for v in t.values())
                 and (abs(d[1])+abs(d[-2])>0.).all(),'nonelastic channel or empty source')
        h = sc._h(np.arange(2*self.top+1),k[:,None,None]*self.distances[:,None])
        out = np.empty((2,3,len(k)))
        for L in np.unique(levels):
            idx = np.flatnonzero(levels==L)
            n = max(np.searchsorted(s.l,L,side='right') for s in self.sectors)
            # Bound the temporary matrices independently of the energy count.
            batch = max(1,min(64,2_000_000//(n*n)))
            for start in range(0,len(idx),batch):
                ids = idx[start:start+batch]
                for j,s in enumerate(self.sectors):
                    out[j][:,ids] = s.solve(h[ids],t,d,ids,L)
        values = out[:,0].sum(axis=0)/3.
        _require(np.isfinite(out).all() and min(values)>0.,'invalid elastic strength')
        flux = out[:,1].sum(axis=0)/(3*values)
        residual = out[:,2].max(axis=0)
        _require(max(flux)<1.e-8 and max(residual)<1.e-8,'flux or equation residual failed')
        return dict(values=values,flux=flux,residual=residual)
