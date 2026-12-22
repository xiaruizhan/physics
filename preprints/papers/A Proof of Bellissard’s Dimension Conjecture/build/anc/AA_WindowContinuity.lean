module

public import AA_WindowBounds
import Mathlib.Analysis.Complex.Schwarz

/-! # From affine-line control to genuine continuity on a parameter window -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.WindowAnchors.Bound
open HalfShift.Chart Metric Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h C R : ℝ} {S : Set Params} {F : Params → E} {p q : Params}

theorem radial (f : Bound h C S F) (hb : ball p R ⊆ S) (hq : q ∈ ball p R) :
    dist (F q) (F p) ≤ 2 * Real.exp (C/h) / R * dist q p := by
  by_cases he : q = p
  · simp [he]
  have hd := dist_pos.mpr he
  let γ : ℂ → Params := fun z => p + z • (q - p)
  have hg : Differentiable ℂ γ := by unfold γ; fun_prop
  have h₀ : γ 0 = p := by simp [γ]
  have h₁ : γ 1 = q := by simp [γ]
  have ht : MapsTo γ (ball 0 (R / dist q p)) S := by
    intro z hz
    apply hb
    rw [mem_ball,dist_zero_right,lt_div_iff₀ hd] at hz
    rw [mem_ball,dist_eq_norm,show γ z = _ from rfl,add_sub_cancel_left,norm_smul,
      ← dist_eq_norm]
    exact hz
  have hz : (1:ℂ) ∈ ball 0 (R / dist q p) := by
    rw [mem_ball,dist_zero_right,norm_one,lt_div_iff₀ hd,one_mul]
    exact hq
  have ha : DifferentiableOn ℂ (F ∘ γ) (ball 0 (R / dist q p)) :=
    fun z hz => (f.hol γ hg z (ht hz)).differentiableAt.differentiableWithinAt
  have hm : MapsTo (F ∘ γ) (ball 0 (R / dist q p))
      (closedBall ((F ∘ γ) 0) (2 * Real.exp (C/h))) := by
    intro z hz
    rw [mem_closedBall,dist_eq_norm_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm _ (ht hz))
      (f.norm _ (ht (mem_ball_self (nonempty_ball.mp ⟨_,hz⟩)))))
  have hu := Complex.dist_le_div_mul_dist_of_mapsTo_ball ha hm hz
  rw [Function.comp_apply,Function.comp_apply,h₀,h₁,dist_zero_right,norm_one,mul_one,
    div_div_eq_mul_div] at hu
  exact hu.trans_eq (by ring)

theorem continuousAt (f : Bound h C S F) (hp : S ∈ 𝓝 p) : ContinuousAt F p := by
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hp
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have ht : Tendsto (fun q => 2 * Real.exp (C/h) / R * dist q p) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp
      (show Tendsto (fun q : Params => q) (𝓝 p) (𝓝 p) from tendsto_id)).const_mul
        (2 * Real.exp (C/h) / R)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall (fun _ => dist_nonneg))
    (eventually_of_mem (ball_mem_nhds p hR) (fun _ hq => f.radial hb hq))

end CriticalAMO.Monodromy.WindowAnchors.Bound
