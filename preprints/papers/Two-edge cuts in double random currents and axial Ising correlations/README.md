# [Two-edge cuts in double random currents and axial Ising correlations](paper.pdf)

**Author:** Xiarui Zhan

**Date:** 18 December 2026

[PDF](paper.pdf) · [LaTeX source](build/main.tex) · [Bibliography](build/references.bib) · [Citation](#citation)

## Abstract

In the union of two independent sourceless Ising currents, consider two vertex-disjoint bonds $ab$ and $cd$, each carrying exactly one line. When those lines form a cut, deleting them splits the endpoints as $ac\mid bd$ or $ad\mid bc$. For a finite zero-field ferromagnet, the sum and difference of the two cut probabilities are proportional to a bond covariance and a determinant of spin correlations, respectively.

For collinear bonds oriented along a lattice axis at separation $r$, let $p_+(r)$ and $p_-(r)$ be the respective cut probabilities conditioned on $a$ and $c$ being connected before deletion. If the axial spin correlation satisfies $g_r=r^{-a+o(1)}$ with $a>0$, reflection positivity gives $D_r=p_-(r)-p_+(r)=r^{-2+o(1)}$. At zero exponential decay rate, two weighted sums characterize the spin and bond decay exponents under the hypotheses of Theorem 4.1.

For the critical nearest-neighbour model on $\mathbb{Z}^3$, Corollary 5.1 gives an unconditional bound for $U_R=(2K_c^2)^{-1}\sum_{r=2}^R rD_r$:

$$
1\leq\liminf_{R\to\infty}\frac{U_R}{\log R}
\leq\limsup_{R\to\infty}\frac{U_R}{\log R}\leq 2.
$$

The bound neither asserts convergence nor determines an exact three-dimensional critical exponent. The numerical comparisons in Section 5.3 use external conformal-bootstrap estimates as conditional inputs.

## Citation

Xiarui Zhan, “[Two-edge cuts in double random currents and axial Ising correlations](https://github.com/xiaruizhan/physics/blob/main/preprints/papers/Two-edge%20cuts%20in%20double%20random%20currents%20and%20axial%20Ising%20correlations/paper.pdf),” unrefereed preprint (2026).

```bibtex
@misc{zhan2026twoedgecuts,
  author       = {Zhan, Xiarui},
  title        = {{Two-edge cuts in double random currents and axial Ising correlations}},
  howpublished = {Unrefereed preprint},
  year         = {2026},
  note         = {Version of 18 December 2026},
  url          = {https://github.com/xiaruizhan/physics/blob/main/preprints/papers/Two-edge%20cuts%20in%20double%20random%20currents%20and%20axial%20Ising%20correlations/paper.pdf}
}
```

## Rebuilding the PDF

Run the following from this paper's directory with TeX Live, BibTeX and `latexmk` installed:

```sh
cd build
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=out main.tex
```

The result is `build/out/main.pdf`. The distributed `paper.pdf` is built from the same sources.

## Status

This is an unrefereed preprint. AI tools were used for drafting and checking the arguments. These checks are not a substitute for independent human peer review.
