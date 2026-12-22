module

public import AA_RectangleBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! # Half-plane propagation with nonuniform polynomial growth -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Barrier
open Complex Set Metric Filter
open scoped Topology

variable {f : ℂ → ℂ} {K δ L : ℝ} {m : ℕ}

def damp (δ : ℝ) (z : ℂ) := 1 + δ*z

theorem damp_lower (hδ : 0 < δ) (z : ℂ) (hz : 0 ≤ z.re) : 1 ≤ ‖damp δ z‖ := by
  apply le_trans _ (re_le_norm _)
  simp only [damp,add_re,one_re,re_ofReal_mul]
  exact le_add_of_nonneg_right (mul_nonneg hδ.le hz)

theorem damp_ne (hδ : 0 < δ) (z : ℂ) (hz : 0 ≤ z.re) : damp δ z ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (damp_lower hδ z hz))

theorem damp_large (hδ : 0 < δ) (z : ℂ) :
    δ * ‖z‖ ≤ ‖damp δ z‖ + 1 := by
  have h := norm_sub_le (damp δ z) 1
  simpa [damp,norm_mul,abs_of_pos hδ] using h

theorem growth_factor (hδ : 0 < δ) (z : ℂ) (hz : 0 ≤ z.re) :
    1 + ‖z‖ ≤ (1+2/δ) * ‖damp δ z‖ := by
  have h := damp_lower hδ z hz
  rw [add_mul,one_mul]
  apply add_le_add h
  rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
  linarith [damp_large hδ z]

theorem outside (hδ : 0 < δ) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K * (1 + ‖z‖)^m)
    (z : ℂ) (hz : 0 ≤ z.re) (hr : (K*(1+2/δ)^m+1)/δ ≤ ‖z‖) :
    ‖f z‖ ≤ ‖damp δ z‖^(m+1) := by
  have hk : K * (1+2/δ)^m ≤ ‖damp δ z‖ := by
    rw [div_le_iff₀ hδ] at hr
    linarith [damp_large hδ z]
  refine (hg z hz).trans ?_
  calc
    _ ≤ K * ((1+2/δ) * ‖damp δ z‖)^m := by
      gcongr
      exact growth_factor hδ z hz
    _ ≤ _ := by
      rw [mul_pow,← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right hk (by positivity)

theorem damped (hf : HolRight f) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K * (1 + ‖z‖)^m)
    (hb : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (hδ : 0 < δ) (z : ℂ) (hz : 0 ≤ z.re) :
    ‖f z‖ ≤ ‖damp δ z‖^(m+1) := by
  let R := max (‖z‖+1) ((K*(1+2/δ)^m+1)/δ)
  have hr : ‖z‖ + 1 ≤ R := le_max_left _ _
  have hr' : (K*(1+2/δ)^m+1)/δ ≤ R := le_max_right _ _
  have hp : 0 < R := lt_of_lt_of_le (by positivity) hr
  have htest (w : ℂ) (hw : 0 ≤ w.re) :
      ‖f w / damp δ w^(m+1)‖ ≤ 1 ↔ ‖f w‖ ≤ ‖damp δ w‖^(m+1) := by
    rw [norm_div,norm_pow,div_le_iff₀ (pow_pos
      (norm_pos_iff.mpr (damp_ne hδ w hw)) _),one_mul]
  apply (htest z hz).mp
  apply rectangle (f := fun w => f w / damp δ w^(m+1)) hp (neg_lt_self hp)
  · intro w hw _
    refine (hf w hw.1).div ?_ (pow_ne_zero _ (damp_ne hδ w hw.1))
    unfold damp
    fun_prop
  · intro w hw _ he
    apply (htest w hw.1).mpr
    rcases he with h|h|h|h
    · exact (hb w h).trans (one_le_pow₀ (damp_lower hδ w hw.1))
    · exact outside hδ hK hg w hw.1 (hr'.trans (h ▸ re_le_norm w))
    · exact outside hδ hK hg w hw.1 (hr'.trans (by linarith [(abs_le.mp (abs_im_le_norm w)).1]))
    · exact outside hδ hK hg w hw.1 (hr'.trans (h ▸ im_le_norm w))
  · exact ⟨hz,by linarith [re_le_norm z]⟩
  · exact abs_le.mp ((abs_im_le_norm z).trans (by linarith))

theorem halfplane (hf : HolRight f) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K * (1 + ‖z‖)^m)
    (hb : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1) (z : ℂ) (hz : 0 ≤ z.re) : ‖f z‖ ≤ 1 := by
  have hc : Continuous (fun d : ℝ => ‖damp d z‖^(m+1)) := by
    unfold damp
    fun_prop
  have hlim : Tendsto (fun d : ℝ => ‖damp d z‖^(m+1)) (𝓝[>] 0) (𝓝 1) := by
    simpa [damp] using (hc.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  exact ge_of_tendsto hlim ((eventually_mem_nhdsWithin).mono fun _ hδ =>
    damped hf hK hg hb hδ z hz)

/-- R9: the polynomial exponent and prefactor may depend arbitrarily on
the external frequency. Only the real high-energy bound enters the rate. -/
theorem propagate_polynomial (hf : HolRight f) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K * (1 + ‖z‖)^m)
    (hb : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ 1)
    (href : ∀ z : ℂ, 0 ≤ z.re → ‖f (star z)‖ = ‖f z‖)
    {c h : ℝ} (hc : 0 < c) (hh : 0 < h)
    (hsmall : ∀ x : ℝ, 5 ≤ x → ‖f x‖ ≤ Real.exp (-(c/h)))
    (x : ℝ) (hx : 0 ≤ x) :
    ‖f x‖ ≤ Real.exp (-(c * rate * min x 1 / h)) := by
  rw [show c * rate * min x 1 / h = c/h * rate * min x 1 by ring]
  exact half_axis hf (div_pos hc hh).le (halfplane hf hK hg hb) href hsmall x hx

end CriticalAMO.Barrier
