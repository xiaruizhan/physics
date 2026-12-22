# A Proof of Bellissard’s Dimension Conjecture

**Xiarui Zhan · Peking University · December 2026**

[PDF](paper.pdf) · [LaTeX](build/main.tex) · [Lean 4 proof](build/anc/) · [Download the source and proof (ZIP)](source.zip) · [Citation](#citation)

Unrefereed preprint submitted to arXiv (cond-mat.dis-nn).

## Abstract

We prove that the Hausdorff dimension of the spectrum of the critical almost Mathieu operator is constant for Lebesgue-almost every frequency, on a single set of frequencies that works for all phases. The proof compares the full spectra at selected returns of the Gauss map. By exchanging the two translation directions of an entire matrix solution, we construct arcs along which bounded solutions can be transferred back to the initial frequency. A mixed Wronskian estimate controls the relative motion of rational spectral centers along these arcs. It yields an injection of the return spectrum into the initial spectrum whose inverse has a Hölder exponent arbitrarily close to one. A recurrence argument then proves constancy without identifying the common value. The constancy theorem is formalized in Lean 4.

## Formal verification

The Lean project formalizes **Theorem 1.1** for the full operator spectrum. The same set of frequencies of full Lebesgue measure works for every phase. The bounds in Corollary 1.2 also use two results from the literature. The paper does not determine the numerical value of the common dimension.

The [theorem statement](build/anc/AA_Statement.lean), [independent statement check](build/anc/CheckQuestion.lean), and [proof replay](build/anc/ReplayProof.lean) are included. See the [project README](build/anc/README.md) for dependencies, expected output, and the scope of the checks.

From this directory, with Elan, Git, and a POSIX shell installed:

```sh
cd build/anc
shasum -a 256 -c SHA256SUMS
lake exe cache get
sh verify.sh
```

If using the ZIP instead, start in its extracted `anc/` directory. To compile the paper, run `latexmk -pdf -halt-on-error main.tex` in the directory containing `main.tex`.

## Author's contribution and use of AI

The author directed the work of OpenAI Codex agents, which developed the mathematical proof, wrote the Lean formalization, and drafted the manuscript. The author understands the main steps of the proof. The author takes full responsibility for the correctness of the results presented in this paper.

## Citation

```bibtex
@misc{zhan2026bellissard,
  author       = {Zhan, Xiarui},
  title        = {A Proof of {Bellissard}'s Dimension Conjecture},
  year         = {2026},
  howpublished = {Unrefereed preprint},
  url          = {https://github.com/xiaruizhan/physics/tree/main/preprints/papers/A%20Proof%20of%20Bellissard%E2%80%99s%20Dimension%20Conjecture}
}
```
