module

public import AA_CodeTail
public import AA_Birkhoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! # Vanishing truncation loss for typical digit orbits -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {a K : Ω → ℕ}

/-- The digit-tail averages converge simultaneously for every cutoff.
Their limits tend to zero by dominated convergence. -/
theorem ae_tendsto_tailCost_div [IsProbabilityMeasure μ] (hT : Ergodic T μ) (ha : Measurable a)
    (hi : Integrable (fun x => Real.log (K x)) μ) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ᵐ x ∂μ, ∀ A,
      Tendsto (fun n : ℕ => tailCost (fun i => a (T^[i] x)) (fun i => K (T^[i] x)) A n / n)
        atTop (𝓝 (τ A)) := by
  let g (A : ℕ) (x : Ω) := if A < a x then Real.log (K x) else 0
  have hg (A : ℕ) : Integrable (g A) μ := by
    have hS : MeasurableSet {x | A < a x} := measurableSet_lt measurable_const ha
    refine (hi.indicator hS).congr ?_
    filter_upwards with x
    by_cases h : A < a x <;> simp [g, h]
  refine ⟨fun A => ∫ x, g A x ∂μ, ?_, ?_⟩
  · have hdom (A : ℕ) : ∀ᵐ x ∂μ, ‖g A x‖ ≤ ‖Real.log (K x)‖ := by
      filter_upwards with x
      by_cases h : A < a x <;> simp [g, h]
    have hlim : ∀ᵐ x ∂μ, Tendsto (fun A => g A x) atTop (𝓝 0) := by
      filter_upwards with x
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (a x)] with A hA
      simp [g, not_lt.mpr hA]
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖Real.log (K x)‖)
      (fun A => (hg A).aestronglyMeasurable) hi.norm hdom hlim
  · exact ae_all_iff.mpr fun A => ae_tendsto_birkhoffSum_div hT (hg A)

/-- E2's linear alphabet size has integrable logarithm if the digit's
logarithm is integrable. -/
theorem integrable_log_digit_card [IsFiniteMeasure μ] {C : ℕ} (hC : 0 < C)
    (hi : Integrable (fun x => Real.log (1 + (a x : ℝ))) μ) :
    Integrable (fun x => Real.log ((C * (1 + a x) : ℕ) : ℝ)) μ := by
  refine ((integrable_const (Real.log C)).add hi).congr ?_
  filter_upwards with x
  have h1 : 0 < 1 + (a x : ℝ) := add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Real.log_mul (Nat.cast_pos.mpr hC).ne' h1.ne']
  rfl

/-- Combine the two facts for the size K = C(1+a) from (E2). -/
theorem ae_tendsto_digit_tailCost_div [IsProbabilityMeasure μ]
    (hT : Ergodic T μ) (ha : Measurable a) {C : ℕ} (hC : 0 < C)
    (hi : Integrable (fun x => Real.log (1 + (a x : ℝ))) μ) :
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ ∀ᵐ x ∂μ, ∀ A,
      Tendsto (fun n : ℕ => tailCost (fun i => a (T^[i] x))
        (fun i => C * (1 + a (T^[i] x))) A n / n) atTop (𝓝 (τ A)) :=
  ae_tendsto_tailCost_div (K := fun x => C * (1 + a x)) hT ha (integrable_log_digit_card hC hi)

/-- Remove the tail error after passing to limiting tables. For each
cutoff the finite alphabet and even the chosen block size may change. -/
theorem le_of_vanishing_code_tails {τ : ℕ → ℝ} {L H : ℝ}
    (hτ : Tendsto τ atTop (𝓝 0))
    (h : ∀ᶠ A in atTop, ∃ k : ℕ, 0 < k ∧ (k : ℝ) * (L - τ A) ≤ k * H) :
    L ≤ H := by
  have ht : Tendsto (fun A => L - τ A) atTop (𝓝 L) := by
    simpa only [sub_zero] using hτ.const_sub L
  refine le_of_tendsto ht ?_
  filter_upwards [h] with A hA
  obtain ⟨k, hk, hle⟩ := hA
  exact le_of_mul_le_mul_left hle (Nat.cast_pos.mpr hk)

end CriticalAMO
