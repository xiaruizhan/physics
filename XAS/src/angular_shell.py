"""Nested angular cutoffs for an elastic two-shell cluster. No scan input.

Use axial rotations, horizontal reflection, and the equivalence of opposite
dipole sources. Solve both spinor sectors in complex m, retaining all sites.
"""
import numpy as np
from scipy.interpolate import CubicSpline
from scipy.linalg import solve_triangular
from scipy.sparse import block_diag, csr_matrix, diags
from scipy.special import eval_legendre, sph_harm_y, spherical_jn, spherical_yn

from . import scattering as sc, spinor
from .atomic_photo import HARTREE_EV


def _require(ok, message):
    if not ok:
        raise ValueError(message)


def sector_residual(error, norm):
    """A symmetry-forbidden sector can have zero drive and zero solution."""
    return error/norm if norm else (0. if error==0. else np.inf)


def atom_radius(z):
    r,_ = sc.geometry(z,2)
    sep = np.linalg.norm(r[:,None]-r,axis=2)
    return .5*float(sep[sep>0].min())


def match(lib, atom, kinetic_eV, top, env=None, *, scale=1.):
    """Match interior and exterior P,Q at the sphere, including high l.

    The caller supplies the actual kinetic energy above the constant exterior
    potential. The metal chemical potential is not added here.
    """
    e = np.asarray(kinetic_eV, float)/HARTREE_EV
    _require(atom.converged and atom.core_hole==0. and atom.occupations['1s1/2']==2.
             and atom.Z in sc.LATTICE and e.ndim==1 and e.size and (e>0.).all()
             and np.isfinite(e).all() and type(top) is int and 1<=top<=18, 'bad angular grid')
    c = atom.c
    k = np.sqrt(e*(2+e/c**2))
    radius = env.radius if env is not None else atom_radius(atom.Z)
    grid = spinor.radius_mesh(1.e-7, radius, k.max(), scale)
    r = spinor.gaussian_nodes(grid)
    v = (env.field(r) if env is not None else
         CubicSpline(atom.r,atom.r*atom.v,extrapolate=False)(r)/r)
    u = CubicSpline(atom.r,atom.large_1s,extrapolate=False)(r)
    w = CubicSpline(atom.midpoints,atom.small_1s,extrapolate=False)(r)
    _require(max(abs(u[-1]).max(),abs(w[-1]).max())<1.e-7, 'truncated K source')
    x, t, d = radius*k, {}, {}
    for j in range(-top-1,top+1):
        if j==0:
            continue
        l = spinor.ell(j)
        gamma = np.sqrt(j**2-(atom.Z/c)**2)
        ratio = c*(gamma+j)/atom.Z if j>0 else -atom.Z/(c*(gamma-j))
        P,Q,M = spinor.propagate(lib,grid,v,u,w,j,e,c,[1.,ratio]).T

        def exterior(f):
            a = f(l,x)
            return x*a, k*((1+j)*a+x*f(l,x,derivative=True))/(2*c+e/c)

        jp,jq = exterior(spherical_jn)
        np_,nq = exterior(spherical_yn)
        hp,hq = jp+1j*np_, jq+1j*nq
        denom = P*hq-Q*hp
        _require(np.isfinite(denom).all() and (abs(denom)>0).all(), 'singular radial match')
        t[j] = (Q*jp-P*jq)/denom
        if l==1:
            d[j] = (jp*hq-jq*hp)/denom*M*np.sqrt((2+e/c**2)/(np.pi*k))
    return k,t,d


class Translator:
    """H(R) = D(R) H_z(|R|) D(R)* in complex spherical harmonics."""
    def __init__(self, top):
        self.top = top
        self.l = sc.degrees(top)
        self.m = np.arange(len(self.l)) - self.l*(self.l+1)
        l,m = self.l,self.m
        z,w = np.polynomial.legendre.leggauss(2*top+1)
        Y = self._harmonics(np.arccos(z),np.zeros_like(z)).real
        a,b = l[:,None],l[None,:]
        same = m[:,None]==m[None,:]
        coef = []
        for p in range(2*top+1):
            sign = (-1.)**((p+a-b)//2)
            valid = same & (abs(a-b)<=p) & (p<=a+b) & ((p+a+b)%2==0)
            W = .5*(2*p+1)*w*eval_legendre(p,z)
            # Exact zeros imposed BEFORE multiplication by large irregular waves.
            coef.append(np.where(valid,sign*((Y.T*W)@Y),0.))
        self.coef = np.asarray(coef)
        self.u,self.w = sc.sphere(2*top)
        self.Y = self._on_sphere(self.u)

    def _harmonics(self, theta, phi):
        return np.sqrt(4*np.pi)*sph_harm_y(self.l,self.m,theta[:,None],phi[:,None])

    def _on_sphere(self, u):
        return self._harmonics(np.arccos(np.clip(u[:,2],-1.,1.)),np.arctan2(u[:,1],u[:,0]))

    def rotation(self, R):
        z = R/np.linalg.norm(R)
        x = np.cross(z,np.eye(3)[np.argmin(abs(z))])
        x /= np.linalg.norm(x)
        Y = self._on_sphere(self.u @ np.column_stack((x,np.cross(z,x),z)))
        blocks = []
        for l in range(self.top+1):
            s = slice(l*l,(l+1)**2)
            blocks.append(csr_matrix((self.Y[:,s].conj().T*self.w) @ Y[:,s]))
        return block_diag(blocks,format='csr')

    def axis(self, x):
        p = np.arange(len(self.coef))
        h = spherical_jn(p,x) + 1j*spherical_yn(p,x)
        return np.einsum('p,pij->ij',h,self.coef)


def _orbits(r,n):
    """Return representatives and their images and stabilizers under C_nh."""
    todo = set(range(len(r)))
    result = []
    while todo:
        i = min(todo)
        images, stabilizer = {}, []
        for m in range(n):
            angle = 2*np.pi*m/n
            c,s = np.cos(angle),np.sin(angle)
            for mirror in (0,1):
                R = np.array([[c,-s,0],[s,c,0],[0,0,(-1)**mirror]])
                dr = np.linalg.norm(r - R@r[i],axis=1)
                j = int(dr.argmin())
                _require(dr[j]<1.e-8 and j in todo, 'broken lattice symmetry')
                images.setdefault(j,(m,mirror))
                if j==i:
                    stabilizer.append((m,mirror))
        result.append((i,images,stabilizer))
        todo.difference_update(images)
    return result


def _prefixes(A, rhs, stops):
    """Block Gaussian elimination. Yield every requested leading solution.

    Each prefix uses its own row pivots inside the new block. Pivoting across
    a cutoff would mix the smaller physical problem with omitted channels.
    """
    start = 0
    for stop in stops:
        s = slice(start,stop)
        tail = slice(stop,None)
        block = np.linalg.solve(A[s,s],np.column_stack((rhs[s],A[s,tail])))
        rhs[s] = block[:,:rhs.shape[1]]
        A[s,tail] = block[:,rhs.shape[1]:]
        rhs[tail] -= A[tail,s]@rhs[s]
        A[tail,tail] -= A[tail,s]@A[s,tail]
        A[s,s] = 0.
        yield stop,solve_triangular(A[:stop,:stop],rhs[:stop],unit_diagonal=True,
                                    lower=False,check_finite=False)
        start = stop


class _Sector:
    """2 M and i times the horizontal-reflection eigenvalue label a sector."""
    def __init__(self, orbits, n, top, M2, eta, sources):
        states = []
        for l in range(top+1):
            for i,_,stabilizer in orbits:
                for m in range(-l,l+1):
                    for s in (-1,1):  # twice the spin projection
                        j = (M2-s)//2-m
                        h = eta*s*(-1)**(l+m)
                        if all((j*p)%n==0 and h**q==1 for p,q in stabilizer):
                            states.append((i,l,m,s))
        i,l,m,s = np.array(states).T
        self.l = l
        self.orbit = {}
        for a,images,_ in orbits:
            for spin in (-1,1):
                idx = np.flatnonzero((i==a)&(s==spin))
                phases = {}
                for b,(p,q) in images.items():
                    rot = ((M2-s[idx])//2-m[idx])*2j*np.pi*p/n
                    h = eta*s[idx]*(-1.)**(l[idx]+m[idx])
                    phases[b] = np.exp(rot)*h**q
                self.orbit[a,spin] = (idx,l[idx]*(l[idx]+1)+m[idx],phases)
        # Clebsch-Gordan projector onto l+1/2 in the surviving (m,s) pairs.
        pos = {state:a for a,state in enumerate(states)}
        u = np.sqrt((l+1+s*m)/(2*l+1))
        links = [(a,pos[i,l,m+s,-s]) for a,(i,l,m,s) in enumerate(states) if abs(m+s)<=l]
        a,b = np.array(links).T
        N = len(l)
        self.plus = diags(u*u)+csr_matrix((u[a]*u[b],(a,b)),shape=(N,N))
        self.source = np.zeros((N,len(sources)))
        for j,(m,s) in enumerate(sources):
            self.source[pos[0,1,m,s],j] = 1.

    def operator(self, t):
        p = np.array([t.get(-j-1,0.) for j in self.l])
        m = np.array([t.get(j,0.) for j in self.l])
        return (diags(m)+diags(p-m)@self.plus).tocsr()

    def accumulate(self, H, matrix, i, j, b):
        for spin in (-1,1):
            u,l,ori = self.orbit[i,spin]
            v,m,src = self.orbit[j,spin]
            if len(u) and len(v):
                weight = np.sqrt(len(ori)/len(src))*src[b]
                H[np.ix_(u,v)] += matrix[np.ix_(l,m)]*weight

    def solve(self, H, t, d, levels):
        T = self.operator(t)
        q = self.operator({j:np.sqrt(complex(a)) for j,a in t.items()})
        S = self.operator(d) @ self.source
        A = np.eye(len(H)) - q @ (q @ H.T).T
        rhs = q @ (H @ S)
        stops = np.searchsorted(self.l,levels,side='right')
        checks = []
        for n,y in _prefixes(A,rhs,stops):
            X = S[:n]+q[:n,:n]@y
            Y = H[:n,:n]@X
            outgoing = T[:n,:n]@Y
            residual = sector_residual(np.linalg.norm(X-S[:n]-outgoing),np.linalg.norm(X))
            local = np.vdot(S[:n],S[:n]+Y+2*outgoing).real
            full = np.vdot(X,X+Y).real
            checks.append((local,abs(local-full),residual))
        return np.array(checks).T


class Shells:
    """Two-shell Nb or Zr. No changes of lattice, potential, or photon axis."""
    def __init__(self, z, top):
        _require(z in sc.LATTICE and type(top) is int and 1<=top<=18, 'bad structure or cutoff')
        self.top = top
        self.channels = tuple(range(-top-1,0))+tuple(range(1,top+1))
        r,_ = sc.geometry(z,2)
        n = 4 if z==41 else 3
        orbits = _orbits(r,n)
        self.sectors = [_Sector(orbits,n,top,3,1,[(1,1)]),
                        _Sector(orbits,n,top,1,-1,[(0,1),(1,-1)])]
        self.tr = Translator(top)
        self.pairs = []
        for i,_,_ in orbits:
            for j,images,_ in orbits:
                for b in images:
                    if i!=b:
                        R = r[i]-r[b]
                        self.pairs.append((i,j,b,float(np.linalg.norm(R)),self.tr.rotation(R)))

    def solve(self, k, t, d, low=3):
        _require(type(low) is int and 1<=low<=self.top and np.isfinite(k) and k>0.
                 and set(t)==set(self.channels) and set(d)=={1,-2}
                 and np.isfinite(list(d.values())).all() and abs(d[1])+abs(d[-2])>0.
                 and all(np.isfinite(a) and abs(abs(1.+2*a)-1.)<1.e-10 for a in t.values()),
                 'invalid energy, elastic phase, or source')
        levels = np.arange(low,self.top+1)
        H = [np.zeros((len(s.l),len(s.l)),complex) for s in self.sectors]
        axial = {}
        for i,j,b,R,D in self.pairs:
            if R not in axial:
                axial[R] = self.tr.axis(k*R)
            V = (D.conj() @ (D @ axial[R]).T).T
            for s,h in zip(self.sectors,H):
                s.accumulate(h,V,i,j,b)
        rows = np.stack([s.solve(h,t,d,levels) for s,h in zip(self.sectors,H)])
        values = rows[:,0].sum(axis=0)/3
        flux = rows[:,1].sum(axis=0)/(3*values)
        residual = rows[:,2].max(axis=0)
        _require(np.isfinite(rows).all() and min(values)>0. and max(flux)<1.e-8
                 and max(residual)<1.e-8, 'angular solve or optical theorem failed')
        return dict(values=values,flux=flux,residual=residual)
