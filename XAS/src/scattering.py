"""Relativistic elastic cluster scattering, outgoing Hankel convention.

Real spherical harmonics with unit norm under dOmega/(4*pi). The source
maps a Cartesian polarization and a core spin to an outgoing partial wave.
The finite point group reduces the full map, including its spin indices.
"""
from functools import lru_cache
from itertools import permutations, product
import numpy as np
from scipy.special import sph_harm_y, spherical_jn, spherical_yn
from .atomic_photo import BOHR_M

LATTICE = {41: (3.3004,3.3004), 40: (3.232,5.1476)}
PAULI = np.array([[[0.,1.],[1.,0.]],[[0.,-1j],[1j,0.]],[[1.,0.],[0.,-1.]]])
BASIS = np.concatenate((np.eye(2)[None],1j*PAULI))


def _check(ok, reason):
    if not ok:
        raise ValueError(reason)


def geometry(z, shells):
    """Central site first. All distances in bohr. Include each radial shell in full."""
    _check(z in LATTICE and type(shells) is int and 0<=shells<=6, 'unsupported structure')
    a,c = LATTICE[z]
    if z==41:
        vectors = np.eye(3)*a
        basis = [[0.,0.,0.],[.5,.5,.5]]
        group = [np.eye(3)[list(p)]*s for p in permutations(range(3))
                 for s in product([1.,-1.],repeat=3)]
    else:
        vectors = np.array([[a,0,0],[-a/2,np.sqrt(3)*a/2,0],[0,0,c]])
        basis = [[0.,0.,0.],[2/3,1/3,.5]]
        # In-plane reflection parallel to the lateral shift of layer B.
        group = []
        for angle in np.arange(3)*2*np.pi/3:
            for parity,sign in product([1.,-1.],repeat=2):
                t = angle+(np.pi/3 if parity<0 else 0.)
                u,v = np.cos(t),np.sin(t)
                group.append([[u,-parity*v,0],[v,parity*u,0],[0,0,sign]])
    shifts = np.array(list(product(range(-4,5),repeat=3)))
    xyz = (shifts[:,None]+np.asarray(basis)).reshape(-1,3) @ vectors
    d = np.linalg.norm(xyz,axis=1).round(9)
    keep = np.flatnonzero(d<=np.unique(d)[shells])
    return xyz[keep[np.argsort(d[keep],kind='stable')]]*(1.e-10/BOHR_M),np.array(group)


def degrees(lmax):
    x = np.arange(lmax+1)
    return np.repeat(x,2*x+1)


@lru_cache(None)
def _unitary(l):
    """Complex m coefficients of the real harmonics, with p in x,y,z order."""
    C = np.zeros((2*l+1,)*2,complex)
    C[l,l] = 1.
    for m in range(1,l+1):
        C[l+m,l+m] = (-1)**m/np.sqrt(2.)
        C[l-m,l+m] = 1./np.sqrt(2.)
        C[l+m,l-m] = -1j*(-1)**m/np.sqrt(2.)
        C[l-m,l-m] = 1j/np.sqrt(2.)
    return C[:,[2,0,1]] if l==1 else C


def harmonics(u, lmax):
    v = np.asarray(u,float)
    r = np.linalg.norm(v,axis=-1)
    _check(np.all(np.isfinite(r)&(r>0)), 'expected a direction')
    th = np.arccos(np.clip(v[...,2]/r,-1.,1.))[...,None]
    ph = np.arctan2(v[...,1],v[...,0])[...,None]
    return np.sqrt(4.*np.pi)*np.concatenate([
        (sph_harm_y(l,np.arange(-l,l+1),th,ph) @ _unitary(l)).real
        for l in range(lmax+1)],axis=-1)


def sphere(degree):
    """Product quadrature exact for all polynomials up to degree."""
    z,w = np.polynomial.legendre.leggauss(1+degree//2)
    p = np.arange(degree+1)*2.*np.pi/(degree+1)
    s = np.sqrt(1.-z*z)
    xyz = np.stack([s[:,None]*np.cos(p),s[:,None]*np.sin(p),
                    np.broadcast_to(z[:,None],(z.size,p.size))],-1)
    return xyz.reshape(-1,3), np.repeat(w/(2*p.size),p.size)


@lru_cache(None)
def jplus(l):
    """Project to j=l+1/2 using the Pauli spin, in orbital-major order."""
    C = _unitary(l)
    m = np.arange(-l,l+1,dtype=float)
    plus = np.diag(np.sqrt((l-m[:-1])*(l+m[:-1]+1)),-1)
    L = [(plus+plus.T)/2,(plus-plus.T)/(2j),np.diag(m)]
    LS = sum(np.kron(C.conj().T @ A @ C,s) for A,s in zip(L,PAULI))
    return ((l+1)*np.eye(2*(2*l+1))+LS)/(2*l+1)


@lru_cache(None)
def _gaunt(lmax):
    u,w = sphere(4*lmax)
    Y = harmonics(u,2*lmax)
    a = Y[:,:(lmax+1)**2]
    tensor = ((Y*w[:,None]).T @ (a[:,:,None]*a[:,None,:]).reshape(len(w),-1))
    ell = degrees(lmax)
    exponent = degrees(2*lmax)[:,None,None]+ell[None,:,None]-ell[None,None,:]
    # Odd parity Gaunt products vanish exactly. Remove quadrature roundoff
    # before high-order Hankel functions can magnify it at low k.
    t = tensor.reshape(exponent.shape)
    t[(abs(t)<2.e-13)|(exponent%2!=0)] = 0.
    return t*(-1.)**(exponent//2)


def coefficients(R,lmax):
    g = _gaunt(lmax)
    y = harmonics(R,2*lmax)
    return np.stack([np.tensordot(y[l*l:(l+1)**2],g[l*l:(l+1)**2],axes=1)
                     for l in range(2*lmax+1)])


def _h(l,x):
    return spherical_jn(l,x)+1j*spherical_yn(l,x)


def translation(R,lmax,k):
    """Convert an outgoing wave at j into regular waves at i, R = Ri-Rj."""
    x = np.linalg.norm(R)*k
    return np.tensordot(_h(np.arange(2*lmax+1),x),coefficients(R,lmax),axes=1)


@lru_cache(None)
def _map_plus(l):
    # Represent a spin matrix by I, i*sigma_x, i*sigma_y, i*sigma_z.
    n = 2*l+1
    left = jplus(l).reshape(n,2,n,2)
    A = .5*np.einsum('aij,ximk,bkj->xamb',BASIS.conj(),left,BASIS)
    _check(abs(A.imag).max()<1.e-13,'non-real Pauli map')
    return np.kron(A.real.reshape(4*n,4*n),np.eye(3))


def _representations(group,lmax):
    u,w = sphere(2*lmax)
    Y = harmonics(u,lmax)
    D = harmonics(u @ group.transpose(0,2,1),lmax).transpose(0,2,1) @ (Y*w[:,None])
    A = np.zeros((len(group),4,4))
    A[:,0,0] = 1.
    A[:,1:,1:] = np.linalg.det(group)[:,None,None]*group
    # Outgoing orbital, spin map and incoming polarization.
    B = np.einsum('gij,gab->giajb',A,group).reshape(len(group),12,12)
    return [np.einsum('gij,gab->giajb',D[:,l*l:(l+1)**2,l*l:(l+1)**2],B)
            .reshape(len(group),12*(2*l+1),-1) for l in range(lmax+1)]


def _orbits(r,group,lmax):
    rep = _representations(group,lmax)
    left = set(range(len(r)))
    groups = []
    offset = 0
    while left:
        i = min(left)
        dist = np.linalg.norm((group@r[i])[:,None]-r,axis=-1)
        _check(dist.min(axis=1).max()<1.e-8,'structure is not invariant')
        images = dist.argmin(axis=1)
        sites, rotations = np.unique(images,return_index=True)
        _check(set(sites)<=left and i in sites,'invalid orbit')
        left.difference_update(sites)
        bases, labels = [], []
        for l in range(lmax+1):
            projector = rep[l][images==i].mean(axis=0)
            plus = _map_plus(l)
            for j,P in [(-l-1,plus),(l,np.eye(len(plus))-plus)]:
                projected = projector @ P
                val,V = np.linalg.eigh((projected+projected.T)/2.)
                _check(np.max(np.abs(val*(1-val)))<1.e-9,'invalid symmetry projector')
                keep = V[:,val>.5]
                if keep.size:
                    bases.append((l,rep[l][rotations] @ keep/np.sqrt(len(sites))))
                    labels += [j]*keep.shape[1]
        d = len(labels)
        W = np.zeros((len(sites), (lmax+1)**2,12,d))
        col = 0
        for l,b in bases:
            end = col+b.shape[-1]
            W[:,l*l:(l+1)**2,:,col:end] = b.reshape(len(sites),2*l+1,12,-1)
            col = end
        groups.append((sites,W,slice(offset,offset+d),labels))
        offset += d
    return groups


class Cluster:
    """One irreducible map for all three polarizations and both core spins."""
    def __init__(self,r,group,lmax):
        r = np.asarray(r,float)
        group = np.asarray(group,float)
        _check(type(lmax) is int and 1<=lmax<=6 and r.ndim==2 and r.shape[1]==3 and len(r)
               and np.isfinite(r).all() and np.linalg.norm(r[0])<1.e-11
               and group.ndim==3 and group.shape[1:]==(3,3) and len(group)
               and np.max(abs(group@group.transpose(0,2,1)-np.eye(3)))<1.e-11,'invalid cluster')
        d = np.linalg.norm(r[:,None]-r,axis=2)
        _check(np.sum(d<1.e-9)==len(r),'duplicate sites')
        groups = _orbits(r,group,lmax)
        self.channels = tuple(range(-lmax-1,0))+tuple(range(1,lmax+1))
        self.kappa = np.array([j for _,_,_,labels in groups for j in labels])
        self.size = len(self.kappa)
        self.r = r.copy()
        self.lmax = lmax
        self.dipole = np.zeros(self.size)
        sites,W,cut,_ = groups[0]
        self.dipole[cut] = np.trace(W[0,1:4,:3,:],axis1=0,axis2=1)
        self.dipole[~np.isin(self.kappa,[1,-2])] = 0.
        for j,n in [(1,1.),(-2,2.)]:
            _check(abs(np.sum(self.dipole[self.kappa==j]**2)-n)<1.e-11,'missing source')
        # Restrict to a representative output site. Equivariance makes
        # every other row in that orbit contribute the same contraction.
        # Do not allocate an N_lm x N_lm matrix at each energy.
        blocks = []
        for I,A,si,_ in groups:
            for J,B,sj,_ in groups:
                if sj.start<si.start:
                    continue
                block = {}
                for b,j in enumerate(J):
                    if I[0]==j:
                        continue
                    R = r[I[0]]-r[j]
                    radius = float(np.round(np.linalg.norm(R),11))
                    C = coefficients(R,lmax)
                    f = C @ B[b].reshape(len(B[b]),-1)
                    tmp = len(I)*(A[0].reshape(-1,len(A[0,0,0])).T @
                                  f.reshape(len(C),-1,B.shape[-1]))
                    block[radius] = block.get(radius,0.)+tmp
                if block:
                    blocks.append((si,sj,np.array(list(block)),np.stack(list(block.values()))))
        self.blocks = blocks

    def matrix(self,k):
        _check(np.isfinite(k) and k>0., 'bad wave number')
        H = np.zeros((self.size,self.size),complex)
        for si,sj,dist,T in self.blocks:
            h = _h(np.arange(2*self.lmax+1),k*dist[:,None])
            M = (h.ravel() @ T.reshape(h.size,-1)).reshape(T.shape[2:])
            H[si,sj] = M
            if si!=sj:
                H[sj,si] = M.T
        return H

    def strength(self,wavenumbers,t,d):
        """Spin and polarization average. Each t=(S-1)/2 in the Hankel convention."""
        k = np.asarray(wavenumbers,float)
        _check(k.ndim==1 and k.size and set(t)==set(self.channels) and set(d)=={1,-2}
               and all(np.shape(a)==k.shape and np.isfinite(a).all() for a in [*t.values(),*d.values()]),
               'invalid scattering or source data')
        _check(all(np.max(abs(abs(1+2*a)-1.))<1.e-10 for a in t.values()),'nonelastic t matrix')
        phases = np.stack([t[j] for j in self.kappa],axis=1)
        drive = np.stack([d.get(j,np.zeros_like(k)) for j in self.kappa],axis=1)*self.dipole
        out = []
        for wave,T,S in zip(k,phases,drive):
            H = self.matrix(wave)
            # Split t on both sides of H. The direct source survives a zero t.
            q = np.sqrt(T.astype(complex))
            A = np.eye(len(T)) - q[:,None]*H*q[None,:]
            scattered = q*np.linalg.solve(A,q*(H@S))
            X = S+scattered
            Y = H@X
            # Local flux identity, and a separate check using all sites.
            val = (np.vdot(S,S).real+np.vdot(S,(1.+2.*T)*Y).real)/3.
            total = np.vdot(X,(np.eye(len(T))+H.real)@X).real/3.
            _check(np.isfinite(val) and val>=0. and abs(val-total)<1.e-8*max(1.e-10,total)
                   and np.linalg.norm(scattered-T*Y)<2.e-8*max(1.e-10,np.linalg.norm(X)),
                   'failed optical theorem or solve residual')
            out.append(val)
        return np.array(out)


def full_flux(r,lmax,k,t,d,order=72):
    """Independent full spinor solve and direct integration of outgoing waves."""
    m = (lmax+1)**2
    n = 2*m*len(r)
    T = np.zeros((2*m,2*m),complex)
    for l in range(lmax+1):
        cut = slice(2*l*l,2*(l+1)**2)
        P = jplus(l)
        T[cut,cut] = t[-l-1]*P + t.get(l,0.)*(np.eye(len(P))-P)
    source = np.zeros((n,6),complex)
    source[2:8] = d[-2]*jplus(1)+d[1]*(np.eye(6)-jplus(1))
    A = np.eye(n,dtype=complex)
    for i,x in enumerate(r):
        for j,y in enumerate(r):
            if i!=j:
                A[2*m*i:2*m*(i+1),2*m*j:2*m*(j+1)] = -T @ np.kron(translation(x-y,lmax,k),np.eye(2))
    X = np.linalg.solve(A,source).reshape(len(r)*m,12)
    u,w = sphere(order)
    amp = harmonics(u,lmax)*(-1j)**degrees(lmax)
    phase = np.exp(-1j*k*(u@r.T))
    far = (phase[:,:,None]*amp[:,None,:]).reshape(len(w),-1) @ X
    return float(w@(abs(far)**2).sum(axis=1)/6.)
