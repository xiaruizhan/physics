module

public import AA_CenterTransfer
public import AA_WronskianSlope

/-! # Direct reduction to a geometric crossing, with the full arithmetic
and center-distortion estimates discharged. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Gauss Chambers Filter
open scoped Topology

theorem controlled : Q10 := Wronskian.Q10

/-- A uniform lower bound for the source dimension, for any one
reflecting arc in the small-height chart and a typical target. -/
theorem arc_comparison (M : ℝ) (hM : 1 ≤ M) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α ω : ℝ, Typical α → SqrtDigitBound α → sqrtCost α ≤ M →
      ∀ P : Crossing δ, P.reflects α ω → spectrumDim α ≤ Real.exp ε * spectrumDim ω := by
  obtain ⟨C,hC,hb⟩ := controlled M hM
  refine ⟨min (1/8) (ε/C),by positivity,?_⟩
  intro α ω hα hs hk P hp
  let a := digitPath α
  have ha : ∀ n, 0 < a n := fun n => (hα.1 n).2.2.1
  have hq (n : ℕ) := (denom_data ha).positive (n+1)
  have hη (n : ℕ) : IsPrimitiveRoot (root (convergent a (n+1))) (denom a (n+1)) :=
    root_primitive (hq n) (convergent_coprime a _)
  have hr : Tendsto (fun n : ℕ => convergent a (n+1)) atTop (𝓝 α) :=
    hα.tendsto_convergent.comp (tendsto_add_atTop_nat 1)
  refine P.Q12 hp (hα.1 0).2.1 hr hq hη (fun n => hb _ _ (hq n) (hη n)
    (convergent_arithmetic ha (Nat.succ_pos _) (zero_le_one.trans hM) ?_))
      (min_le_left _ _) hC.le ?_
  · exact fun m => (hs.cost m).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  · rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)

theorem bellissard_of_crossing (hw : W12) : Bellissard :=
  bellissard_of_Q10_W12 controlled hw

end CriticalAMO.Distortion
