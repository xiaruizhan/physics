module

public import AA_WordMass
public import AA_CodeTail
import Mathlib.Tactic.Linarith

/-! # From initial Frostman sections to empirical entropy budgets

At fixed truncation and grid scales, first pass to a common subsequence
for the bounded continuous observables and finite empirical tables.
The terminal-symbol and Frostman constants disappear after division by
the word length. Tail and mesh errors are kept separate.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter
open scoped Topology

variable {X Ω I : Type*} [MeasurableSpace X] [PseudoMetricSpace Ω]
  [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {σ : Measure X} {μ : Measure Ω}
  {p : ℕ → X → Ω} {n : ℕ → ℕ} {E : LowerEnvelope Ω I}

/-- Testing weak convergence of the empirical distributions along n.
No compactness or stationarity of the initial law is assumed. -/
def EmpiricalLimit (σ : Measure X) (p : ℕ → X → Ω) (n : ℕ → ℕ) (μ : Measure Ω) : Prop :=
  ∀ F : Ω → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun j => (∑ i ∈ Finset.range (n j), ∫ x, F (p i x) ∂σ) / n j)
      atTop (𝓝 (∫ z, F z ∂μ))

theorem EmpiricalLimit.wordScore [IsProbabilityMeasure σ] (h : EmpiricalLimit σ p n μ)
    (E : LowerEnvelope Ω I) (hn : Tendsto n atTop atTop)
    (hp : ∀ i, AEMeasurable (p i) σ) (s δ J : ℝ) (M : ℕ) :
    Tendsto (fun j => (∫ x, E.wordScore p s δ J M (n j) x ∂σ) / n j)
      atTop (𝓝 (s * ((∫ z, E.L M z ∂μ) - (E.B + M * δ)))) := by
  have hw := h (E.L M) (E.continuous M)
    ⟨M, fun z => by rw [abs_of_nonneg (E.nonneg M z)]; exact E.le_cap M z⟩
  have hl := ((hw.sub_const (E.B + M * δ)).const_mul s).sub
    ((tendsto_const_div_atTop_nhds_zero_nat J).comp hn)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  rw [E.integral_wordScore hp, sub_div, mul_div_assoc, sub_div,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hj).ne']
  rfl

namespace WordGeometry
variable {W U V : Type*} [Fintype U] [Fintype V] [PseudoMetricSpace X]
  [IsProbabilityMeasure σ] {Z : ℕ → X → W} {Y : ℕ → X → V}
  {S : Set X} {d : ℕ → X → X → ℝ} {a K : ℕ → ℕ}
  {δ A R s κ τ : ℝ} {cut k N : ℕ}

omit [Fintype U] in
/-- Finite-length inequality with the full tail cost and the missing
last increment both explicit. -/
theorem block_bound (h : WordGeometry E S Z p d δ A R) (M : ℕ)
    (hp : ∀ i, AEMeasurable (p i) σ)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hs : 0 ≤ s)
    (hY : ∀ i v, MeasurableSet {x | Y i x = v})
    (r : ResidualCode σ Y Z (tailCard a K cut)) (hK : ∀ i, 0 < K i)
    (hN : 0 < N) :
    s * ((∑ i ∈ Finset.range N, ∫ x, E.L M (p i x) ∂σ) - N * (E.B + M * δ))
      - (κ + s * (A + R + (M - E.B - M * δ))) - tailCost a K cut N ≤
      blockEntropy σ Y 0 N := by
  rw [← E.integral_wordScore hp]
  exact r.integral_sub_tailCost_le hY hK (E.integrable_wordScore hp _ _ _ _ _)
    (h.ae_mass_le M hN hS hf hs)

/-- The one-step envelope estimate at fixed grid, cutoff, base
partition and block length. Only the initial law has a Frostman bound.
The empirical limit μ can be taken along a subsequence. -/
theorem entropy_bound (h : WordGeometry E S Z p d δ A R) (M : ℕ)
    (hp : ∀ i, AEMeasurable (p i) σ)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hs : 0 ≤ s)
    (hY : ∀ i v, MeasurableSet {x | Y i x = v}) (b : ℕ → U)
    (r : ResidualCode σ Y Z (tailCard a K cut)) (hK : ∀ i, 0 < K i)
    (hn : Tendsto n atTop atTop) (hμ : EmpiricalLimit σ p n μ)
    (hτ : Tendsto (fun j => tailCost a K cut (n j) / n j) atTop (𝓝 τ))
    {q : U → (Fin k → V) → ℝ}
    (hq : ∀ u v, Tendsto (fun j => empiricalBlockLaw σ Y b (n j) k u v) atTop (𝓝 (q u v))) :
    k * (s * ((∫ z, E.L M z ∂μ) - (E.B + M * δ)) - τ) ≤ condCodeEntropy q := by
  let J := κ + s * (A + R + (M - E.B - M * δ))
  refine r.e5_limit hY b hK (G := fun j => E.wordScore p s δ J M (n j)) hn
    (Eventually.of_forall fun j => E.integrable_wordScore hp _ _ _ _ _) ?_
    (hμ.wordScore E hn hp s δ J M) hτ hq
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  exact h.ae_mass_le M hj hS hf hs

end WordGeometry

variable [PseudoMetricSpace X]

/-- A single empirical limit and a family of finite tests approaching H
from above. The grid, tail cutoff, finite alphabets, base partition and
block length can all depend on ε. No estimate on the integrated
transverse rate or on any envelope is assumed here. -/
def EntropyApprox (E : LowerEnvelope Ω I) (μ : Measure Ω) (H : ℝ) (σ : Measure X) : Prop :=
  ∃ (p : ℕ → X → Ω) (n : ℕ → ℕ),
    (∀ i, AEMeasurable (p i) σ) ∧ Tendsto n atTop atTop ∧ EmpiricalLimit σ p n μ ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ (W U V : Type) (_ : Fintype U) (_ : Fintype V)
        (Z : ℕ → X → W) (Y : ℕ → X → V) (b : ℕ → U)
        (S : Set X) (d : ℕ → X → X → ℝ) (δ A R τ : ℝ)
        (a K : ℕ → ℕ) (cut k : ℕ) (q : U → (Fin k → V) → ℝ),
        (∀ᵐ x ∂σ, x ∈ S) ∧ WordGeometry E S Z p d δ A R ∧
        (∀ i v, MeasurableSet {x | Y i x = v}) ∧
        Nonempty (ResidualCode σ Y Z (tailCard a K cut)) ∧ (∀ i, 0 < K i) ∧
        Tendsto (fun j => tailCost a K cut (n j) / n j) atTop (𝓝 τ) ∧
        (∀ u v, Tendsto (fun j => empiricalBlockLaw σ Y b (n j) k u v)
          atTop (𝓝 (q u v))) ∧
        0 < k ∧ δ ≤ ε ∧ τ ≤ ε ∧ condCodeEntropy q ≤ k * (H + ε)

namespace EntropyApprox
variable {H s κ : ℝ}

/-- Explicit joint error bound. The test scale ε is sent to zero
for each fixed M, not uniformly in M. -/
theorem integral_error [IsProbabilityMeasure σ] (h : EntropyApprox E μ H σ)
    (hs : 0 < s) (hf : FrostmanBalls σ s κ) (M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    s * ((∫ z, E.L M z ∂μ) - E.B) ≤ H + (2 + s * M) * ε := by
  obtain ⟨p, n, hp, hn, hμ, ha⟩ := h
  obtain ⟨W, U, V, fU, fV, Z, Y, b, S, d, δ, A, R, τ, a, K, cut, k, q, hS, hg,
    hY, ⟨r⟩, hK, hτ, hq, hk, hmesh, htail, hcond⟩ := ha ε hε
  have hbound := hg.entropy_bound M hp hS hf hs.le hY b r hK hn hμ hτ hq
  have hle := le_of_mul_le_mul_left (hbound.trans hcond) (Nat.cast_pos.mpr hk)
  have herr := mul_le_mul_of_nonneg_left hmesh (mul_nonneg hs.le (Nat.cast_nonneg M))
  linarith only [hle, herr, htail]

/-- The envelope inequalities in the one-step variational criterion. -/
theorem integral_bound [IsProbabilityMeasure σ] (h : EntropyApprox E μ H σ)
    (hs : 0 < s) (hf : FrostmanBalls σ s κ) :
    ∀ M, (∫ z, E.L M z ∂μ) ≤ H / s + E.B := by
  intro M
  rw [← sub_le_iff_le_add, le_div_iff₀' hs]
  have hl := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (2 + s * M)).const_add H
  rw [mul_zero, add_zero] at hl
  exact ge_of_tendsto' hl fun i => h.integral_error hs hf M (by positivity)

/-- Direct specialization to the real-line Frostman input of the
spectral problem. -/
theorem integral_bound_of_frostmanLaw {ν : Measure ℝ} {S : Set ℝ}
    (h : EntropyApprox E μ H ν) (hs : 0 < s) (hν : FrostmanLaw S s ν) :
    ∀ M, (∫ z, E.L M z ∂μ) ≤ H / s + E.B := by
  have hprob := hν.1
  obtain ⟨κ, hf⟩ := hν.balls hs.le
  exact h.integral_bound hs hf

end EntropyApprox

end CriticalAMO
