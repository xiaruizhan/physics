module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! # Propagating exponential smallness from a real interval

Two rectangular barriers replace a logarithmic potential on a slit.
Only a maximum modulus theorem on bounded rectangles is used.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Barrier
open Complex Set Metric
open scoped Real Topology

variable {f : ℂ → ℂ} {a b c d L : ℝ}

theorem rectangle_bound {B : ℝ} (hab : a < b) (hcd : c < d)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d → DifferentiableAt ℂ f z)
    (hbd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d →
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → ‖f z‖ ≤ B)
    (z : ℂ) (hx : z.re ∈ Icc a b) (hy : z.im ∈ Icc c d) : ‖f z‖ ≤ B := by
  let U := Ioo a b ×ℂ Ioo c d
  have hcl : closure U = Icc a b ×ℂ Icc c d := by
    rw [show U = _ from rfl,closure_reProdIm,closure_Ioo hab.ne,closure_Ioo hcd.ne]
  have hd : DifferentiableOn ℂ f (closure U) := by
    rw [hcl]
    exact fun w hw => (hf w hw.1 hw.2).differentiableWithinAt
  refine norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_Ioo a b).reProdIm (isBounded_Ioo c d))
    ⟨hd.mono subset_closure,hd.continuousOn⟩ ?_ (hcl.symm ▸ (show z ∈ Icc a b ×ℂ Icc c d from ⟨hx,hy⟩))
  intro w hw
  have hc : w ∈ closure U := frontier_subset_closure hw
  rw [hcl] at hc
  apply hbd w hc.1 hc.2
  rw [frontier_reProdIm,frontier_Ioo hab,frontier_Ioo hcd] at hw
  rcases hw with hh|hv
  · exact Or.inr (Or.inr hh.2)
  · exact (show w.re = a ∨ w.re = b from hv.1).imp_right Or.inl

theorem rectangle (hab : a < b) (hcd : c < d)
    (hf : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d → DifferentiableAt ℂ f z)
    (hbd : ∀ z : ℂ, z.re ∈ Icc a b → z.im ∈ Icc c d →
      (z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d) → ‖f z‖ ≤ 1)
    (z : ℂ) (hx : z.re ∈ Icc a b) (hy : z.im ∈ Icc c d) : ‖f z‖ ≤ 1 := by
  exact rectangle_bound hab hcd hf hbd z hx hy

def quad (z : ℂ) := 1 - 4*(z - 11/2)^2 + 6*I*z

theorem quad_re (z : ℂ) : (quad z).re =
    1 - 4*(z.re-11/2)^2 + 4*z.im^2 - 6*z.im := by
  norm_num [quad,sq,mul_re,mul_im,div_re,div_im,normSq_apply]
  ring

def HolRight (f : ℂ → ℂ) := ∀ z : ℂ, 0 ≤ z.re → DifferentiableAt ℂ f z

private theorem weight_bound (x w : ℂ) (b : ℝ) (hx : ‖x‖ ≤ Real.exp (-b))
    (hw : w.re ≤ b) : ‖x * exp w‖ ≤ 1 := by
  rw [norm_mul,norm_exp]
  calc
    _ ≤ Real.exp (-b) * Real.exp b :=
      mul_le_mul hx (Real.exp_le_exp.mpr hw) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero]

private theorem unweight (x w : ℂ) (b : ℝ) (hx : ‖x * exp w‖ ≤ 1)
    (hw : b ≤ w.re) : ‖x‖ ≤ Real.exp (-b) := by
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _)]
  rw [norm_mul,norm_exp] at hx
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) (norm_nonneg _)).trans hx

theorem vertical (hf : HolRight f) (hL : 0 ≤ L)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1)
    (hsmall : ∀ x : ℝ, x ∈ Icc 5 6 → ‖f x‖ ≤ Real.exp (-L))
    (z : ℂ) (hz : z.re = 11/2) (hy : z.im ∈ Icc 0 (1/16)) :
    ‖f z‖ ≤ Real.exp (-(L/2)) := by
  apply unweight _ (L * quad z)
  · apply rectangle (a := 5) (b := 6) (c := 0) (d := 1/4)
      (f := fun w => f w * exp (L * quad w)) (by norm_num) (by norm_num)
    · intro w hx _
      apply (hf w ((by norm_num : (0:ℝ) ≤ 5).trans hx.1)).mul
      unfold quad
      fun_prop
    · intro w hx hw he
      rcases hw with ⟨hu,hv⟩
      by_cases hy' : w.im = 0
      · apply weight_bound _ _ L
        · have h : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hy']
          exact h ▸ hsmall w.re hx
        rw [re_ofReal_mul,quad_re,hy']
        exact mul_le_of_le_one_right hL (by nlinarith [sq_nonneg (w.re - 11/2)])
      apply weight_bound _ _ 0
      · simpa using hunit w ((by norm_num : (0:ℝ) ≤ 5).trans hx.1)
      rw [re_ofReal_mul,quad_re]
      apply mul_nonpos_of_nonneg_of_nonpos hL
      rcases he with h|h|h|h
      · rw [h]; nlinarith
      · rw [h]; nlinarith
      · contradiction
      · rw [h]; nlinarith [sq_nonneg (w.re - 11/2)]
    · rw [hz]; norm_num
    · exact ⟨hy.1,hy.2.trans (by norm_num)⟩
  · rw [re_ofReal_mul,quad_re,hz]
    nlinarith [mul_nonneg hL (sq_nonneg z.im),mul_le_mul_of_nonneg_left hy.2 hL]

def rate : ℝ := (2 * Real.exp (44*π))⁻¹

theorem rate_pos : 0 < rate := by unfold rate; positivity

theorem rate_le : rate ≤ 1 := by
  unfold rate
  apply inv_le_one_of_one_le₀
  linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 44*π by positivity)]

def left (z : ℂ) := exp (8 * π * z) - 1

theorem left_re (z : ℂ) : (left z).re = Real.exp (8*π*z.re) * Real.cos (8*π*z.im) - 1 := by
  simp [left,exp_re]

theorem left_bound (z : ℂ) (hz : z.re = 11/2) :
    rate * (left z).re ≤ 1/2 := by
  rw [left_re,hz,show (8*π*(11/2)) = 44*π by ring,rate,inv_mul_le_iff₀ (by positivity)]
  linarith [mul_le_of_le_one_right (Real.exp_pos (44*π)).le (Real.cos_le_one (8*π*z.im))]

theorem left_sides (z : ℂ) (hz : z.re = 0 ∨ z.im = -(1/16) ∨ z.im = 1/16) :
    (left z).re ≤ 0 := by
  rw [left_re]
  rcases hz with he|he|he
  · simpa [he] using sub_nonpos.mpr (Real.cos_le_one (8*π*z.im))
  · rw [he,show 8*π*(-(1/16)) = -(π/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
    simp
  · rw [he,show 8*π*(1/16) = π/2 by ring,Real.cos_pi_div_two]
    simp

theorem left_lower (x : ℝ) (hx : 0 ≤ x) : x ≤ (left x).re := by
  rw [left_re,ofReal_re,ofReal_im,mul_zero,Real.cos_zero,mul_one]
  have h₁ : 1 ≤ 8*π := by linarith [Real.pi_gt_three]
  linarith [mul_le_mul_of_nonneg_right h₁ hx, Real.add_one_le_exp (8*π*x)]

theorem propagate (hf : HolRight f) (hL : 0 ≤ L)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1)
    (href : ∀ z : ℂ, 0 ≤ z.re → ‖f (star z)‖ = ‖f z‖)
    (hsmall : ∀ x : ℝ, x ∈ Icc 5 6 → ‖f x‖ ≤ Real.exp (-L))
    (x : ℝ) (hx : x ∈ Icc 0 5) :
    ‖f x‖ ≤ Real.exp (-(L * rate * x)) := by
  apply unweight _ (((L * rate : ℝ) : ℂ) * left x)
  · apply rectangle (a := 0) (b := 11/2) (c := -(1/16)) (d := 1/16)
      (f := fun w => f w * exp (((L * rate : ℝ) : ℂ) * left w)) (by norm_num) (by norm_num)
    · intro w hw _
      apply (hf w hw.1).mul
      unfold left
      fun_prop
    · intro w hw hy he
      by_cases hb : w.re = 11/2
      · apply weight_bound _ _ (L/2)
        · rcases le_total 0 w.im with hu|hu
          · exact vertical hf hL hunit hsmall w hb ⟨hu,hy.2⟩
          rw [← href w hw.1]
          apply vertical hf hL hunit hsmall
          · simpa using hb
          · simp only [star_def,conj_im,mem_Icc]
            exact ⟨neg_nonneg.mpr hu,neg_le.mpr hy.1⟩
        rw [re_ofReal_mul,mul_assoc]
        linarith [mul_le_mul_of_nonneg_left (left_bound w hb) hL]
      apply weight_bound _ _ 0
      · simpa using hunit w hw.1
      rw [re_ofReal_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL rate_pos.le)
        (left_sides w (he.imp_right fun h => h.resolve_left hb))
    · exact ⟨hx.1,hx.2.trans (by norm_num)⟩
    · norm_num
  rw [re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left (left_lower x hx.1) (mul_nonneg hL rate_pos.le)

theorem half_axis (hf : HolRight f) (hL : 0 ≤ L)
    (hunit : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ 1)
    (href : ∀ z : ℂ, 0 ≤ z.re → ‖f (star z)‖ = ‖f z‖)
    (hsmall : ∀ x : ℝ, 5 ≤ x → ‖f x‖ ≤ Real.exp (-L))
    (x : ℝ) (hx : 0 ≤ x) :
    ‖f x‖ ≤ Real.exp (-(L * rate * min x 1)) := by
  have hn := mul_nonneg hL rate_pos.le
  rcases le_total x 5 with he|he
  · apply (propagate hf hL hunit href (fun y hy => hsmall y hy.1) x ⟨hx,he⟩).trans
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_left _ _) hn))
  · apply (hsmall x he).trans
    exact Real.exp_le_exp.mpr (neg_le_neg ((mul_le_of_le_one_right hn (min_le_right _ _)).trans
      (mul_le_of_le_one_right hL rate_le)))

end CriticalAMO.Barrier
