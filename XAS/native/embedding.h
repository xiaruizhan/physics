#ifndef XAS_EMBEDDING_H
#define XAS_EMBEDDING_H

#include <stddef.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Counts are numbers of doubles. Arrays must be contiguous and non-overlapping.
 * Complex entries use [real, imag]. Matrices are 2x2 row-major (8 doubles).
 * model = two band centers, two negative hoppings, mode matrix U, then
 *         N >= 1 interleaved pairs of matrices (h_n, V_n), N local sites.
 * energies = M >= 1 complex arguments z with Im(z)>0.
 * green = M complete complex matrices G_00, one for each z.
 * Caller owns all buffers. Discard the entire output after any failure.
 */
enum xas_embedding_status {
    XAS_EMBED_OK = 0,
    XAS_EMBED_SHAPE = 1,
    XAS_EMBED_MODEL = 2,
    XAS_EMBED_ENERGY = 3,
    XAS_EMBED_NUMERICAL = 4
};

int xas_embed2_v1(const double* model, size_t model_len,
                  const double* energies, size_t energies_len,
                  double* green, size_t green_len);

#ifdef __cplusplus
}
#endif

#endif
