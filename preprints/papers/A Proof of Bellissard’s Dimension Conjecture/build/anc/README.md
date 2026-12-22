# A Proof of Bellissard’s Dimension Conjecture

Xiarui Zhan, Peking University

## Reproducing the formal proof

The files in this directory are a self-contained Lean project apart from the standard toolchain and the public dependencies recorded in lake-manifest.json. No compiled Lean artifacts are distributed. Run the commands below from this directory, not its parent. Use an up-to-date Elan installation, Git and a POSIX shell. The toolchain file selects Lean 4.37.1. Mathlib v4.37.1 is pinned to 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf.

    shasum -a 256 -c SHA256SUMS
    lake exe cache get
    sh verify.sh

Linux users may substitute `sha256sum -c SHA256SUMS` for the first command. The checksums check transport integrity, not authorship. The first build needs network access for dependencies and the matching Mathlib cache, and may take considerable time and disk space. To test an entirely new project build, extract into a new directory without a .lake folder. There is no need to delete existing projects or caches.

The script clears Lean search-path overrides, uses one thread, rehashes build inputs and builds AA_Statement. It stops on any command failure. The expected exit code is 0. A prior local build may be reused when inputs match.

1. AA_Statement.lean: critical_almostMathieu_dimension. The printed coordinate identity for every vector and index uniquely determines the bounded operator on complex bilateral l2. The single constant is chosen before the almost-everywhere frequency quantifier; every phase works on that same conull set.
2. CheckQuestion.lean independently elaborates that question using Mathlib imports only. The exported statement is read as data. The expressions are checked structurally after expanding local auxiliary proofs, and the unexpanded expressions are also compared by kernel definitional equality.
3. AA_Verify.lean prints the named formulation, definitions and axiom dependencies. AA_Solution.lean proves CriticalAMO.bellissard and CriticalAMO.bellissard_all_phases.
4. ReplayProof.lean collects the transitive dependency closure, rejects nonlogical declarations and unapproved axioms, compares the three permitted axiom signatures against Lean Init, and replays the declarations in an initially empty kernel environment. It checks that the four targets are theorems with the expected types. This uses the same Lean kernel, not an independent kernel implementation. The diagnostic programs are not imported into the proof.

The standard axioms are propext, Classical.choice and Quot.sound. The script should print an exact match with the independent question and four lines beginning with "Kernel accepted:".

## Scope and provenance

The formal result is almost-sure constancy for the full operator spectrum (Theorem 1.1). The interval in Corollary 1.2 additionally uses separate literature bounds. No numerical value for the constant is established. See Section 10 of the paper for the connection between the geometric and arithmetic arguments and their Lean declarations.

The author directed the work of OpenAI Codex agents, which developed the mathematical proof, wrote the Lean formalization, and drafted the manuscript. The author understands the main steps of the proof. The author takes full responsibility for the correctness of the results presented in this paper.

The local checks are not external peer review.
