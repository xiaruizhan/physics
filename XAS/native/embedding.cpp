#include "embedding.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <complex>
#include <limits>

namespace {
using C = std::complex<double>;
using Mat = std::array<C, 4>;

Mat read_matrix(const double* p) {
    Mat m;
    for (size_t i = 0; i < 4; ++i) m[i] = C(p[2*i], p[2*i+1]);
    return m;
}

Mat adjoint(const Mat& a) {
    return {std::conj(a[0]), std::conj(a[2]), std::conj(a[1]), std::conj(a[3])};
}

Mat mul(const Mat& a, const Mat& b) {
    return {a[0]*b[0] + a[1]*b[2], a[0]*b[1] + a[1]*b[3],
            a[2]*b[0] + a[3]*b[2], a[2]*b[1] + a[3]*b[3]};
}

bool close(const Mat& a, const Mat& b) {
    for (size_t i = 0; i < 4; ++i)
        if (!(std::abs(a[i] - b[i]) <= 1e-13)) return false;
    return true;
}

bool finite(const Mat& a) {
    for (const auto& x : a)
        if (!std::isfinite(x.real()) || !std::isfinite(x.imag())) return false;
    return true;
}

// A scaled explicit 2x2 adjugate. Refuse nearly singular pivots rather than
// injecting extra broadening. Do not generalize this inverse to larger blocks.
bool invert(const Mat& a, Mat& g) {
    double scale = 0.;
    for (const auto& x : a) scale = std::max(scale, std::abs(x));
    if (!std::isfinite(scale) || scale == 0.) return false;
    Mat v;
    for (size_t i = 0; i < 4; ++i) v[i] = a[i] / scale;
    const C det = v[0]*v[3] - v[1]*v[2];
    if (!(std::abs(det) > 64*std::numeric_limits<double>::epsilon()))
        return false;
    g = {v[3]/det/scale, -v[1]/det/scale, -v[2]/det/scale, v[0]/det/scale};
    return finite(g);
}

// Choose the root with positive imaginary part for Im z > 0. Scaling avoids
// forming a large w*w directly. No real-axis poles are allowed by the ABI.
C band(C z, double center, double hopping) {
    const C w = z - center;
    const double scale = std::max(std::abs(w), std::abs(hopping));
    const C x = w/scale;
    const double t = hopping/scale;
    C s = std::sqrt(x*x - 4.*t*t);
    if (s.imag() < 0. || (s.imag() == 0. && x.real() < 0.)) s = -s;
    return (2./(x+s))/scale;
}
}  // namespace

extern "C" int xas_embed2_v1(const double* model, size_t model_len,
                              const double* energies, size_t energies_len,
                              double* green, size_t green_len) {
    if (!model || !energies || !green || model_len < 28 || (model_len-12)%16
        || !energies_len || energies_len%2 || green_len%8
        || green_len/8 != energies_len/2) return XAS_EMBED_SHAPE;

    for (size_t i = 0; i < model_len; ++i)
        if (!std::isfinite(model[i])) return XAS_EMBED_MODEL;
    const Mat u = read_matrix(model+4);
    if (model[2] >= 0. || model[3] >= 0. ||
        !close(mul(adjoint(u), u), Mat{1.,0.,0.,1.})) return XAS_EMBED_MODEL;
    const size_t cells = (model_len-12)/16;
    for (size_t i = 0; i < cells; ++i) {
        const Mat h = read_matrix(model+12+16*i);
        if (!close(h, adjoint(h))) return XAS_EMBED_MODEL;
    }
    for (size_t k = 0; k < energies_len; k += 2) {
        if (!std::isfinite(energies[k]) || !std::isfinite(energies[k+1]) ||
            energies[k+1] <= 0.) return XAS_EMBED_ENERGY;
    }

    for (size_t k = 0; k < energies_len/2; ++k) {
        const C z(energies[2*k], energies[2*k+1]);
        const Mat d{band(z, model[0], model[2]), 0., 0.,
                    band(z, model[1], model[3])};
        Mat g = mul(mul(u, d), adjoint(u));
        if (!finite(g)) return XAS_EMBED_NUMERICAL;
        // Stream the right-hand half-chain into the next local block.
        for (size_t n = cells; n > 0; --n) {
            const double* p = model + 12 + 16*(n-1);
            const Mat h = read_matrix(p), v = read_matrix(p+8);
            const Mat sigma = mul(mul(v, g), adjoint(v));
            const Mat a{z-h[0]-sigma[0], -h[1]-sigma[1],
                        -h[2]-sigma[2], z-h[3]-sigma[3]};
            if (!invert(a, g)) return XAS_EMBED_NUMERICAL;
        }
        for (size_t i = 0; i < 4; ++i) {
            green[8*k+2*i] = g[i].real();
            green[8*k+2*i+1] = g[i].imag();
        }
    }
    return XAS_EMBED_OK;
}
