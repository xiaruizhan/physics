module

public import AA_AntiDecayKernel

/-! # Quantitative tails after removing the two poles -/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Filter HalfShift
open scoped Topology Real

variable {h τ c a : ℝ} {z : ℂ} {g : ℂ → ℂ}

theorem pole_norm (h : ℝ) (z : ℂ) :
    ‖pole h z‖ = Real.exp ((z.im/h)^2) * Real.exp (-(z.re/h)^2) / ‖z‖ := by
  rw [pole,norm_div,Complex.norm_exp,← Real.exp_add]
  congr 2
  simp [sq,Complex.mul_re]
  ring

theorem pole_width (hh : 0 < h) (hu : |z.im| ≤ 3*h/2) :
    (z.im/h)^2 ≤ 9/4 := by
  have hb : |z.im/h| ≤ 3/2 := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    linarith
  nlinarith [sq_abs (z.im/h), abs_nonneg (z.im/h)]

theorem pole_line (hh : 0 < h) (hl : h/2 ≤ |z.im|) (hu : |z.im| ≤ 3*h/2) :
    ‖pole h z‖ ≤ (2 * Real.exp (9/4) / h) * Real.exp (-(z.re/h)^2) := by
  have h₀ := hl.trans (Complex.abs_im_le_norm z)
  rw [pole_norm]
  apply (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (pole_width hh hu)) (Real.exp_pos _).le) (by positivity) h₀).trans_eq
  ring

theorem pole_tail (hh : 0 < h) (hu : |z.im| ≤ 3*h/2) (hx : 1 ≤ |z.re|) :
    ‖pole h z‖ ≤ Real.exp (9/4 + (3*π*h/2)^2) * Real.exp (-(3*π)*|z.re|) := by
  rw [pole_norm]
  apply (div_le_self (by positivity) (hx.trans (Complex.abs_re_le_norm _))).trans
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have hsq := sq_nonneg (|z.re|/h - 3*π*h/2)
  have ht : (|z.re|/h - 3*π*h/2)^2 = (z.re/h)^2 - 3*π*|z.re| + (3*π*h/2)^2 := by
    rw [sub_sq,div_pow,sq_abs,div_pow]
    field_simp
  linarith [pole_width hh hu]

theorem sinh_lower {w : ℂ} (hw : 1 ≤ |w.re|) :
    Real.exp |w.re| / 4 ≤ ‖Complex.sinh w‖ := by
  have ha := Real.add_one_le_exp |w.re|
  have hb : Real.exp (-|w.re|) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  rw [Complex.sinh,norm_div,Complex.norm_ofNat]
  rcases le_total 0 w.re with hp|hn
  · have hx := norm_sub_norm_le (Complex.exp w) (Complex.exp (-w))
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re] at hx
    rw [abs_of_nonneg hp] at *
    linarith
  · have hx := norm_sub_norm_le (Complex.exp (-w)) (Complex.exp w)
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,norm_sub_rev] at hx
    rw [abs_of_nonpos hn] at *
    rw [neg_neg] at hb
    linarith

theorem scale_real (h : ℝ) : scale h = ((π/h : ℝ) : ℂ) := by simp [scale]

theorem divisor_lower (hh : 0 < h) (hx : 1 ≤ π/h * |z.re|) :
    Real.exp (π/h * |z.re|) / (4*(π/h)) ≤ ‖divisor h z‖ := by
  have hr : |(scale h * z).re| = π/h * |z.re| := by
    rw [scale_real,Complex.re_ofReal_mul,abs_mul,abs_of_pos (by positivity : 0 < π/h)]
  have hg := sinh_lower (w := scale h * z) (by rwa [hr])
  rw [hr] at hg
  rw [divisor,norm_div,show ‖scale h‖ = π/h by
    rw [scale_real,Complex.norm_real,Real.norm_of_nonneg (by positivity)],← div_div]
  exact div_le_div_of_nonneg_right hg (by positivity)

theorem quotient_tail (hh : 0 < h) (hs : h < 1/8) (hc : 0 < c)
    (hx : 1 ≤ π/h * |z.re|) (hg : ‖g z‖ ≤ c * Real.exp (5*π*|z.re|)) :
    ‖g z / divisor h z‖ ≤ 4*(π/h)*c * Real.exp (-(3*π)*|z.re|) := by
  have hπ : 8*π ≤ π/h := by
    rw [le_div_iff₀ hh]
    nlinarith [Real.pi_pos]
  rw [norm_div]
  apply (div_le_div₀ (by positivity) hg (by positivity) (divisor_lower hh hx)).trans
  calc
    _ = 4*(π/h)*c * Real.exp ((5*π-π/h)*|z.re|) := by
      rw [sub_mul,Real.exp_sub,div_div_eq_mul_div]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
        (by positivity)

def Growth (h : ℝ) (g : ℂ → ℂ) : Prop :=
  ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.re| → |z.im| ≤ 3*h/2 →
    ‖g z‖ ≤ c * Real.exp (5*π*|z.re|)

theorem Side.width (ht : Side h τ) (hw : |z.im-τ| ≤ h) :
    |z.im| ≤ 3*h/2 ∧ |(z - pt 0 (2*τ)).im| ≤ 3*h/2 := by
  rw [Complex.sub_im,pt_im,abs_le,abs_le]
  rw [abs_le] at hw
  rcases ht with rfl|rfl <;> constructor <;> constructor <;> linarith

theorem regular_tail (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hg : Growth h g) (u v : ℂ) :
    ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ |z.re| → |z.im-τ| ≤ h →
      ‖regular h g (pt 0 (2*τ)) u v z‖ ≤ C * Real.exp (-(3*π)*|z.re|) := by
  obtain ⟨c,Y,hc,he⟩ := hg
  let P := Real.exp (9/4 + (3*π*h/2)^2)
  refine ⟨4*(π/h)*c + (P * ‖u‖ + P * ‖v‖),max Y (max 1 (1/(π/h))),fun z hx hz => ?_⟩
  obtain ⟨hy,h₁,h₂⟩ := (show Y ≤ |z.re| ∧ 1 ≤ |z.re| ∧ 1/(π/h) ≤ |z.re| by
    simpa only [max_le_iff] using hx)
  obtain ⟨hL,hR⟩ := ht.width hz
  have hn : z.re ≠ 0 := abs_pos.mp (by linarith)
  have hd : 1 ≤ π/h * |z.re| := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < π/h)).mp h₂
  have h₃ := quotient_tail hh hs hc hd (he z hy hL)
  have h₄ := pole_tail hh hL h₁
  have h₅ := pole_tail hh hR (by simpa using h₁)
  simp only [Complex.sub_re,pt_re,sub_zero] at h₅
  rw [regular_eq u v (ht.at_q hh).1 (divisor_ne_real hh hn)]
  apply (norm_sub_le _ _).trans
  rw [add_mul]
  apply add_le_add h₃
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_right h₄ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₅ (norm_nonneg _))).trans_eq
  unfold P
  ring

theorem strip_of_tails (hh : 0 < h)
    (hg : ∀ z : ℂ, |z.im| ≤ h → AnalyticAt ℂ g z)
    (he : ∃ C Y : ℝ, ∀ z : ℂ, Y ≤ |z.re| → |z.im| ≤ h →
      ‖g z‖ ≤ C * Real.exp (-(3*π)*|z.re|)) :
    ∃ c, OnStrip g (-h) h c (3*π) := by
  obtain ⟨a,Y,hY⟩ := he
  let K := Metric.closedBall (0 : ℂ) (Y+h) ∩ {z : ℂ | |z.im| ≤ h}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le (by fun_prop) continuous_const)
  let f (z : ℂ) := ‖g z‖ / Real.exp (-(3*π)*|z.re|)
  have hf : ContinuousOn f K := by
    have hgc : ContinuousOn g K := fun z hz => (hg z hz.2).continuousAt.continuousWithinAt
    exact hgc.norm.div₀ (by fun_prop) (fun _ _ => (Real.exp_pos _).ne')
  obtain ⟨b,hb⟩ := hK.exists_bound_of_continuousOn hf
  have hw (z : ℂ) : z.im ∈ Set.uIcc (-h) h → |z.im| ≤ h := by
    rw [Set.uIcc_of_le (by linarith : -h ≤ h),Set.mem_Icc,abs_le]
    exact id
  refine ⟨max a b,by positivity,fun z hz => (hg z (hw z hz)).differentiableAt,fun z hz => ?_⟩
  rcases le_total Y |z.re| with hy|hy
  · exact (hY z hy (hw z hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm : z ∈ K := by
      refine ⟨?_,hw z hz⟩
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hy (hw z hz))
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((le_abs_self (f z)).trans ((hb z hm).trans (le_max_right _ _)))

theorem regular_strip {u v : ℂ} (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hg : Differentiable ℂ g) (h₀ : g 0 = u) (hq : g (pt 0 (2*τ)) = -v)
    (hw : Growth h g) :
    ∃ c, OnStrip (shift τ (regular h g (pt 0 (2*τ)) u v)) (-h) h c (3*π) := by
  apply strip_of_tails hh
  · intro z hz
    have hx : |(z + pt 0 τ).im-τ| ≤ h := by simpa using hz
    exact (regular_analytic ht hh (hg.analyticAt _) h₀ hq hx).fun_comp
      (f := fun z => z + pt 0 τ) (by fun_prop)
  obtain ⟨C,Y,hY⟩ := regular_tail hh hs ht hw u v
  refine ⟨C,Y,fun z hx hz => ?_⟩
  simpa [shift] using hY (z + pt 0 τ) (by simpa using hx) (by simpa using hz)

end CriticalAMO.AntiDecay
