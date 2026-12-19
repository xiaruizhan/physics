"""Peak positions for a complete ordered basis. No intensity model or refinement."""
from itertools import product
import numpy as np
from scipy.optimize import linear_sum_assignment
from scipy.signal import find_peaks

EXTINCTION = 1.e-5
RING_WIDTH_DEG = .02
PEAK_SEPARATION = 7


def q_of(two_theta, wavelength):
    """Return 1/d in inverse Å, without a 2π factor."""
    a = np.asarray(two_theta, dtype=float)
    if (not np.isfinite(wavelength) or wavelength <= 0 or not np.all(np.isfinite(a))
            or np.any((a <= 0) | (a >= 180))):
        raise ValueError('invalid Bragg angle or wavelength')
    return 2*np.sin(np.deg2rad(a/2))/wavelength


def rings(angles):
    """Merge unresolved angles relative to each group's first line, without chaining."""
    x = np.sort(np.asarray(angles, dtype=float))
    out = []
    i = 0
    while i < x.size:
        j = np.searchsorted(x, x[i]+RING_WIDTH_DEG, side='right')
        out.append(x[i:j].mean())
        i = j
    return np.asarray(out)


def reflections(lattice, fractional, species, wavelength, bounds_deg):
    """Enumerate unique Friedel pairs and cancel extinct species-wise phase sums."""
    a = np.asarray(lattice, dtype=float)
    x = np.asarray(fractional, dtype=float)
    names = np.asarray(species)
    if (a.shape != (3,3) or not np.isfinite(a).all() or np.linalg.matrix_rank(a) < 3
            or names.ndim != 1 or not len(names) or x.shape != (len(names),3)
            or not np.isfinite(x).all()):
        raise ValueError('need an invertible lattice and ordered full basis')
    qlo,qhi = q_of(bounds_deg, wavelength)
    if qlo >= qhi:
        raise ValueError('invalid measurement window')
    # For row lattice A, g @ A.T = h. Cauchy gives |h_i| <= qmax |a_i|.
    limits = np.ceil(np.linalg.norm(a,axis=1)*qhi).astype(int)
    indices = product(*(range(-n,n+1) for n in limits))
    h = np.asarray([v for v in indices if v > (0,0,0)],dtype=int).reshape(-1,3)
    q = np.linalg.norm(h @ np.linalg.inv(a).T,axis=1)
    keep = (q >= qlo) & (q <= qhi)
    h,q = h[keep],q[keep]
    allowed = np.zeros(q.size,dtype=bool)
    for name in np.unique(names):
        phase = 2j*np.pi*(h @ x[names==name].T)
        allowed |= np.abs(np.exp(phase).mean(axis=1)) > EXTINCTION
    angles = 2*np.rad2deg(np.arcsin(q[allowed]*wavelength/2))
    return dict(angles=rings(angles), friedel_pairs=int(q.size),
                extinct=int(np.count_nonzero(~allowed)))


def measured(text, wavelength):
    """Read the first two TSV fields of the CLS file, excluding trailing padding."""
    header = {}
    rows = []
    for line in text.splitlines():
        if line.startswith('#'):
            k,sep,v = line[1:].partition(':')
            if sep:
                header[k.strip()] = v.strip()
        elif line.strip():
            fields = line.split('\t')
            if len(fields)<2:
                raise ValueError('missing measured column')
            rows.append((float(fields[0]),float(fields[1])))
    if (header.get('Column.1') != '2θ' or header.get('Column.2') != 'Intensity'
            or float(header.get('Beamline.wavelength','nan')) != wavelength):
        raise ValueError('incompatible measurement columns or wavelength')
    n = len(rows)
    while rows and rows[-1] == (0.,0.):
        rows.pop()
    if len(rows)<3 or not np.isfinite(rows).all():
        raise ValueError('missing or invalid measurement')
    angle,y = np.asarray(rows).T
    q_of(angle,wavelength)
    if np.any(np.diff(angle)<=0) or y.max()<=0:
        raise ValueError('invalid scan order or intensity scale')
    return angle,y,n-len(rows)


def peaks(angles, intensity, fraction):
    idx,_ = find_peaks(intensity,prominence=fraction*np.max(intensity),distance=PEAK_SEPARATION)
    return angles[idx]


def match(observed, calculated, tolerance):
    """Maximize one-to-one matches, then minimize total absolute relative q error."""
    obs,calc = [np.asarray(v,dtype=float) for v in (observed,calculated)]
    if not np.isfinite(tolerance) or tolerance <= 0:
        raise ValueError('invalid tolerance')
    for v in (obs,calc):
        if v.ndim!=1 or not np.all(np.isfinite(v)) or np.any(v<=0) or np.any(np.diff(v)<=0):
            raise ValueError('expected increasing finite positive peak positions')
    if not len(obs):
        raise ValueError('no measured peaks')
    error = np.abs(calc[None,:]/obs[:,None]-1.)
    # Each real valid match costs <=1, so an extra dummy is always more costly
    # than rearranging the entire valid assignment. Invalid edges cost infinity.
    dummy = np.full((len(obs),len(obs)), len(obs)+1.,dtype=float)
    cost = np.where(error <= tolerance, error/tolerance, np.inf)
    i,j = linear_sum_assignment(np.hstack((cost,dummy)))
    used = j<len(calc)
    errors = error[i[used],j[used]]
    m = len(errors)
    return dict(matched=m, f1=2*m/(len(obs)+len(calc)),
                mean_abs_relative_q=float(errors.mean()) if m else None)
