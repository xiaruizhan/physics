module

public import AA_RectangleBarrier

/-! # Slit propagation by an elementary quadratic barrier on a square -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Barrier
open Complex Set

namespace Slit
variable {x y D K R t h : ℝ}

def weight (D : ℝ) (z : ℂ) := 1/4 + (D:ℂ)*(z^2-2*z)

theorem re_weight (D : ℝ) (z : ℂ) :
    (weight D z).re = 1/4 + D * (z.re^2 - z.im^2 - 2*z.re) := by
  simp [weight,sq]

theorem low (hD : 0 ≤ D) (hK : 1/4 + K ≤ D)
    (hx : x ∈ Icc 0 1) (he : x = 1 ∨ y = -1 ∨ y = 1) :
    1/4 + D * (x^2 - y^2 - 2*x) ≤ -K := by
  have ht : x^2-y^2-2*x ≤ -1 := by
    rcases he with h | h | h <;> rw [h] <;> nlinarith [hx.1,hx.2,sq_nonneg y]
  linarith [mul_le_mul_of_nonneg_left ht hD]

theorem weighted (c : ℂ) (b : ℝ) (hc : ‖c‖ ≤ Real.exp (-b)) (w : ℂ) (hw : w.re ≤ b) :
    ‖c * exp w‖ ≤ 1 := by
  rw [norm_mul,norm_exp]
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    (by rw [← Real.exp_add, Real.exp_le_one_iff]; linarith)

def chart (R t : ℝ) (z : ℂ) : ℂ := (R:ℂ)/4*((t:ℂ)^2-z^2)

theorem inside (hR : 0 < R) (ht : t ∈ Icc 0 1) (z : ℂ)
    (hx : z.re ∈ Icc 0 1) (hy : z.im ∈ Icc (-1) 1) : ‖chart R t z‖ ≤ R := by
  have hs : ‖z‖^2 ≤ 2 := by
    rw [Complex.sq_norm,normSq_apply]
    nlinarith [hx.1,hx.2,hy.1,hy.2]
  rw [chart,norm_mul,norm_div,norm_ofNat,Complex.norm_real,Real.norm_of_nonneg hR.le]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : (0:ℝ) ≤ R/4)).trans ?_
  rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht.1]
  nlinarith [mul_le_mul_of_nonneg_left (show t^2 + ‖z‖^2 ≤ 4 by nlinarith [ht.1,ht.2]) hR.le]

theorem edge (hR : 0 < R) (ht : t ∈ Icc 0 1) (z : ℂ)
    (hx : z.re = 0) (hy : z.im ∈ Icc (-1) 1) :
    ∃ x ∈ Icc (R/4*t^2) R, chart R t z = (x:ℂ) := by
  refine ⟨R/4*(t^2 + z.im^2), ⟨?_,?_⟩,?_⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  · nlinarith [mul_le_mul_of_nonneg_left (show t^2 + z.im^2 ≤ 4 by
      nlinarith [hy.1,hy.2,ht.1,ht.2]) hR.le]
  · have hz : z^2 = -((z.im:ℂ)^2) := by apply Complex.ext <;> simp [sq,hx]
    rw [chart,hz,sub_neg_eq_add]
    push_cast
    rfl

theorem choose (D : ℝ) (hd : 1 ≤ D) : ∃ t ∈ Ioo (0:ℝ) 1,
    1/8 ≤ (weight D t).re := by
  have hd' := lt_of_lt_of_le zero_lt_one hd
  let t := 1/(16*D)
  have ht : D*t = 1/16 := by unfold t; field_simp
  refine ⟨t,⟨by unfold t; positivity, (div_lt_one (by positivity : 0 < 16*D)).mpr (by linarith)⟩,?_⟩
  rw [re_weight,ofReal_re,ofReal_im]
  nlinarith [mul_nonneg hd'.le (sq_nonneg t)]

theorem estimate (hR : 0 < R) (ht : t ∈ Icc 0 1) (hD : 0 ≤ D)
    (hK : 1/4 + K ≤ D) (hh : 0 < h) {f : ℂ → ℂ}
    (hf : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ Real.exp (K/h))
    (hc : ∀ x : ℝ, x ∈ Icc (R/4*t^2) R → ‖f x‖ ≤ Real.exp (-(1/(4*h)))) :
    ‖f 0 * exp (weight D t / h)‖ ≤ 1 := by
  have hz : chart R t t = 0 := by simp [chart]
  nth_rw 1 [← hz]
  refine rectangle (f := fun z => f (chart R t z) * exp (weight D z / h))
    (by norm_num : (0:ℝ) < 1) (by norm_num : (-1:ℝ) < 1) ?_ ?_
    t (by simpa) (by norm_num)
  · intro z hx hy
    refine ((hf _ (inside hR ht z hx hy)).1.comp z ?_).mul ?_
    · unfold chart; fun_prop
    · unfold weight; fun_prop
  intro z hx hy he
  rcases he with hx₀|hs
  · apply weighted _ (1/(4*h))
    · obtain ⟨x,hx',he'⟩ := edge hR ht z hx₀ hy
      rw [he']
      exact hc x hx'
    rw [div_ofReal_re,re_weight,hx₀,← div_div]
    apply div_le_div_of_nonneg_right _ hh.le
    nlinarith [mul_nonneg hD (sq_nonneg z.im)]
  apply weighted _ (-(K/h))
  · rw [neg_neg]; exact (hf _ (inside hR ht z hx hy)).2
  rw [div_ofReal_re,re_weight,← neg_div]
  exact div_le_div_of_nonneg_right (low hD hK hx hs) hh.le

end Slit
/-- The radius of the slit is chosen before the frequency, so an
arbitrary fixed exponential growth bound on the disk is affordable. -/
theorem slit (K : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ r ∈ Ioo 0 R, ∀ {h : ℝ} {f : ℂ → ℂ}, 0 < h →
      (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ Real.exp (K/h)) →
      (∀ x : ℝ, x ∈ Icc r R → ‖f x‖ ≤ Real.exp (-(1/(4*h)))) →
      ‖f 0‖ ≤ Real.exp (-(1/(8*h))) := by
  let D : ℝ := max 1 (1/4 + K)
  have hD : 1 ≤ D := le_max_left _ _
  obtain ⟨t,⟨ht,ht'⟩,hw⟩ := Slit.choose D hD
  refine ⟨R/4*t^2,⟨by positivity,?_⟩,?_⟩
  · nlinarith [mul_lt_mul_of_pos_left (show t^2 < 1 by nlinarith) hR]
  intro h f hh hf hc
  have he := Slit.estimate hR ⟨ht.le,ht'.le⟩ (zero_le_one.trans hD) (le_max_right _ _)
    hh hf hc
  rw [norm_mul,norm_exp,div_ofReal_re] at he
  rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos _),← div_div]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hw hh.le))
    (norm_nonneg _)).trans he

end CriticalAMO.Barrier
