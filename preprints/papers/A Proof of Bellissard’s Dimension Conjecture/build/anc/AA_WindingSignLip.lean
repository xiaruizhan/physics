module

public import AA_WindingContinuity
import Mathlib.Tactic.Linarith

/-! # Continuous sign choices preserve one-dimensional Lipschitz estimates -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter
open scoped NNReal Topology

variable {K : ℝ≥0} {f g : ℝ → ℝ} {S : Set ℝ}

private theorem signed_estimate (hs : OrdConnected S) (hf : LipschitzOnWith K f S)
    (hg : ContinuousOn g S) (he : ∀ t ∈ S, |g t| = |f t|)
    {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≤ y) :
    dist (g x) (g y) ≤ (K:ℝ)*dist x y := by
  have hi := hs.out hx hy
  by_cases hz : ∃ z ∈ Icc x y, g z = 0
  · obtain ⟨z,hz,h₀⟩ := hz
    have h₁ : f z = 0 := abs_eq_zero.mp ((he z (hi hz)).symm.trans (by rw [h₀,abs_zero]))
    have h₂ := add_le_add (hf.dist_le_mul _ hx _ (hi hz)) (hf.dist_le_mul _ hy _ (hi hz))
    rw [h₁,Real.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero,
      abs_of_nonpos (sub_nonpos.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr hz.2),
      ← he x hx,← he y hy] at h₂
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxy)]
    exact (abs_sub _ _).trans (by linarith only [h₂])
  have hsame : |g x-g y| = abs (|g x| - |g y|) := by
    rcases le_total (g x) 0 with h|h
    · rcases le_total (g y) 0 with h'|h'
      · rw [abs_of_nonpos h,abs_of_nonpos h',neg_sub_neg,abs_sub_comm]
      exact (hz (intermediate_value_Icc hxy (hg.mono hi) ⟨h,h'⟩)).elim
    rcases le_total 0 (g y) with h'|h'
    · rw [abs_of_nonneg h,abs_of_nonneg h']
    exact (hz (intermediate_value_Icc' hxy (hg.mono hi) ⟨h',h⟩)).elim
  rw [Real.dist_eq,hsame,he x hx,he y hy]
  exact (abs_abs_sub_abs_le _ _).trans (by simpa only [Real.dist_eq] using hf.dist_le_mul _ hx _ hy)

theorem signed_lip (hs : OrdConnected S) (hf : LipschitzOnWith K f S) (hg : ContinuousOn g S)
    (he : ∀ t ∈ S, |g t| = |f t|) : LipschitzOnWith K g S := by
  refine LipschitzOnWith.of_dist_le_mul ?_
  intro x hx y hy
  rcases le_total x y with h|h
  · exact signed_estimate hs hf hg he hx hy h
  rw [dist_comm,dist_comm x]
  exact signed_estimate hs hf hg he hy hx h


end CriticalAMO.Winding
