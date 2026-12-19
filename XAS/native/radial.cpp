// One-electron, finite-box Coulomb problem. Atomic units, real dipole source.
// No implicit continuation beyond the outer Dirichlet wall.
#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <cstddef>
#include <limits>
#include <numeric>
#include <vector>

#ifdef RADIAL_ACCELERATE
// Accelerate's legacy LP64 Fortran ABI. Used only as a control, never by project().
extern "C" void zgtsv_(int*, int*, std::complex<double>*, std::complex<double>*,
                       std::complex<double>*, std::complex<double>*, int*, int*);
#endif

namespace {
using Vec = std::vector<double>;

double dot(const Vec& a, const Vec& b) {
    return std::inner_product(a.begin(), a.end(), b.begin(), 0.0);
}

void apply(const Vec& d, double t, const Vec& x, Vec& y) {
    for (std::size_t i = 0; i < d.size(); ++i)
        y[i] = d[i]*x[i] - t*((i ? x[i-1] : 0.) + (i+1 < d.size() ? x[i+1] : 0.));
}

// T has diagonal d and off-diagonals -t. A positive-definite shifted T
// has all positive leading pivots. Stop at the first nonpositive pivot.
bool below_lowest(const Vec& d, double t, double trial) {
    double shift = trial;
    for (double a : d) {
        double pivot = a - shift;
        if (!(pivot > 0.)) return false;
        shift = trial + t*t/pivot;
    }
    return true;
}

struct Eigenpair {
    Vec v;
    double energy, residual, norm_error;
};

bool lowest(const Vec& d, double t, Eigenpair& pair) {
    const std::size_t n = d.size();
    double hi = *std::min_element(d.begin(), d.end());
    double lo = hi - 2.*t;
    for (int step = 0; step < 54; ++step) {
        const double trial = lo + (hi-lo)/2.;
        if (below_lowest(d, t, trial)) lo = trial;
        else hi = trial;
        if (hi-lo < 1.e-6 * std::max(std::abs(lo), 1.e-3)) break;
    }
    // An explicitly sub-eigenvalue shift prevents singular inverse iteration.
    const double shift = lo - std::max(hi-lo, 64.*std::numeric_limits<double>::epsilon()*t);
    Vec piv(n), y(n);
    for (std::size_t i = 0; i < n; ++i) {
        double p = d[i]-shift - (i ? t*t*piv[i-1] : 0.);
        if (!(p > 0.)) return false;
        piv[i] = 1./p;
    }
    Vec& x = pair.v;
    x.assign(n, 1.);
    for (int step = 0; step < 8; ++step) {
        for (std::size_t i = 1; i < n; ++i) x[i] += t*piv[i-1]*x[i-1];
        x[n-1] *= piv[n-1];
        for (std::size_t i = n-1; i > 0; --i) x[i-1] = (x[i-1] + t*x[i])*piv[i-1];
        const double scale = 1./std::sqrt(dot(x,x));
        for (auto& xi : x) xi *= scale;
        apply(d, t, x, y);
        pair.energy = dot(x,y);
        for (std::size_t i = 0; i < n; ++i) y[i] -= pair.energy*x[i];
        pair.residual = std::sqrt(dot(y,y));
        pair.norm_error = std::abs(dot(x,x)-1.);
        if (pair.residual < 8.e-15 * std::max(1., t)) return true;
    }
    return false;
}

// Schur elimination for b^T ((omega+E0) I - Hp)^-1 b.
// Complex symmetric (NOT Hermitian) elimination: the projected term
// is source*source/pivot, with no conjugation of the transformed source.
// Each lane is an independent energy and only a forward sweep is needed.
void project(const Vec& d, double t, const Vec& b, double e0, int m,
             const double* omega, double* out) {
    constexpr int width = 16;
    using Block = std::array<double, width>;
    for (int start = 0; start < m; start += width) {
        Block zr, zi, ar, ai, br, bi{}, gr{}, gi{};
        const int active = std::min(width, m-start);
        for (int k = 0; k < width; ++k) {
            const int j = 2*(start + std::min(k, active-1));
            zr[k] = omega[j] + e0;
            zi[k] = omega[j+1];
            ar[k] = zr[k] - d[0];
            ai[k] = zi[k];
            br[k] = b[0];
        }
        for (std::size_t i = 0; i < d.size(); ++i) {
            const double next_d = i+1 < d.size() ? d[i+1] : 0.;
            const double next_b = i+1 < d.size() ? b[i+1] : 0.;
            for (int k = 0; k < width; ++k) {
                const double f = 1./(ar[k]*ar[k] + ai[k]*ai[k]);
                const double ur = ar[k]*f, ui = -ai[k]*f;
                const double wr = br[k]*ur - bi[k]*ui;
                const double wi = br[k]*ui + bi[k]*ur;
                gr[k] += br[k]*wr - bi[k]*wi;
                gi[k] += br[k]*wi + bi[k]*wr;
                br[k] = next_b - t*wr;
                bi[k] = -t*wi;
                ar[k] = zr[k] - next_d - t*t*ur;
                ai[k] = zi[k] - t*t*ui;
            }
        }
        for (int k = 0; k < active; ++k) {
            out[2*(start+k)] = gr[k];
            out[2*(start+k)+1] = gi[k];
        }
    }
}

#ifdef RADIAL_ACCELERATE
bool lapack(const Vec& d, double t, const Vec& b, double e0, int m,
            const double* omega, double* out) {
    using C = std::complex<double>;
    int n = static_cast<int>(d.size()), nrhs = 1, info = 0;
    std::vector<C> dl(n-1), du(n-1), diag(n), rhs(n);
    for (int k = 0; k < m; ++k) {
        const C shift(omega[2*k]+e0, omega[2*k+1]);
        std::fill(dl.begin(), dl.end(), t);
        std::fill(du.begin(), du.end(), t);
        for (int i = 0; i < n; ++i) {
            diag[i] = shift - d[i];
            rhs[i] = b[i];
        }
        zgtsv_(&n, &nrhs, dl.data(), diag.data(), du.data(), rhs.data(), &n, &info);
        if (info != 0) return false;
        const C g = std::inner_product(b.begin(), b.end(), rhs.begin(), C{});
        out[2*k] = g.real();
        out[2*k+1] = g.imag();
    }
    return true;
}
#endif
}  // namespace

// Interleaved real/imaginary doubles. Lengths count doubles, not complex entries.
// stats = E1s, E2p, f, TRK, discrete TRK error, max norm error, max residual.
extern "C" int xas_radial_v1(int n, double radius, double z, int backend,
                            const double* omega, std::size_t count, double* out,
                            std::size_t out_count, double* stats, std::size_t nstats) noexcept {
    if (!omega || !out || !stats || n < 8 || count < 2 || count%2 || count != out_count
        || count > std::numeric_limits<int>::max() || nstats != 7
        || !(radius > 0.) || !(z > 0.) || !std::isfinite(radius) || !std::isfinite(z)) return 1;
    for (std::size_t i = 0; i < count; i += 2)
        if (!std::isfinite(omega[i]) || !std::isfinite(omega[i+1]) || omega[i+1] <= 0.) return 2;
    try {
        const int m = static_cast<int>(count/2);
        const double h = radius/(n+1.), t = .5/(h*h);
        Vec s(n), p(n), b(n), y(n);
        for (int j = 0; j < n; ++j) {
            const double r = (j+1.)*h;
            s[j] = 2.*t - z/r;
            p[j] = 2.*t + 1./(r*r) - z/r;
        }
        Eigenpair initial, final;
        if (!lowest(s, t, initial) || !lowest(p, t, final)) return 3;
        const double e0 = initial.energy;
        for (int j = 0; j < n; ++j) b[j] = (j+1.)*h * initial.v[j]/std::sqrt(3.);
        const double dipole = dot(b, final.v);
        stats[0] = e0;
        stats[1] = final.energy;
        stats[2] = 2.*(final.energy-e0)*dipole*dipole;
        apply(p, t, b, y);
        stats[3] = 2.*(dot(b,y)-e0*dot(b,b));
        const double adjacent = std::inner_product(initial.v.begin(), initial.v.end()-1,
                                                  initial.v.begin()+1, 0.);
        stats[4] = std::abs(stats[3] - (2.+adjacent)/3.);
        stats[5] = std::max(initial.norm_error, final.norm_error);
        stats[6] = std::max(initial.residual, final.residual);
        if (backend == 0) project(p, t, b, e0, m, omega, out);
#ifdef RADIAL_ACCELERATE
        else if (backend == 1) {
            if (!lapack(p, t, b, e0, m, omega, out)) return 4;
        }
#endif
        else return 5;
        for (std::size_t i = 0; i < nstats; ++i) if (!std::isfinite(stats[i])) return 6;
        for (std::size_t i = 0; i < count; i += 2)
            if (!std::isfinite(out[i]) || !std::isfinite(out[i+1]) || out[i+1] >= 0.) return 6;
        return 0;
    } catch (...) {
        return 7;
    }
}
