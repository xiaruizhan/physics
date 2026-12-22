module

public import AA_MonodromyCharts

/-! # Gaussian loss in the negative-ray strip (ReviewHalfPlane §2)

All bounds are for one fixed construction. The horizontal base point
is the exact center of the two Gaussian exponents.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix hiding diag
open SmoothCylinder hiding upper
open Filter GaussianEnd RealUpper Monodromy
open Tangent (Mat)
open FrameSection (Vec)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate Real

variable {h e k : ℝ} {s z : ℂ} {u : ℂ → Vec}

def point (h : ℝ) (y : ℂ) : ℂ := (1 + (h : ℂ))/2 + I*y

@[simp] theorem point_re (h : ℝ) (y : ℂ) : (point h y).re = (1+h)/2 - y.im := by
  simp [point]
  ring

@[simp] theorem point_im (h : ℝ) (y : ℂ) : (point h y).im = y.re := by
  simp [point]

def Centered (h : ℝ) (z : ℂ) : Prop := |z.re - (1+h)/2| ≤ h

theorem point_centered {y : ℂ} (hy : |y.im| ≤ h) : Centered h (point h y) := by
  simpa [Centered,sub_right_comm] using hy

theorem exponent_re (h : ℝ) (z : ℂ) :
    (exponent h z).re = -(2*π*z.im) * (z.re - (1+h)/2) / h := by
  simp [exponent,sq,Complex.mul_re,Complex.mul_im]
  ring

theorem exponent_bound (hh : 0 < h) (hz : Centered h z) :
    |(exponent h z).re| ≤ 2*π*|z.im| := by
  rw [exponent_re,abs_div,abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos hh,div_le_iff₀ hh]
  exact mul_le_mul_of_nonneg_left hz (by positivity)

theorem gaussian_bound (hh : 0 < h) (hz : Centered h z) (i : Fin 2) :
    ‖(diag (gaussian h z)) i i‖ ≤ Real.exp (2*π*|z.im|) := by
  have ha := exponent_bound hh hz
  fin_cases i <;> simp [diag,gaussian,Complex.norm_exp,← Real.exp_neg]
  · exact (le_abs_self _).trans ha
  · exact (neg_le_abs _).trans ha

theorem frame_factor (F : ℂ → Mat) (k h : ℝ) (z : ℂ) :
    realFrame k (upper F h) z = realFrame k F (phase z) * diag (gaussian h z) := by
  have hc : diag (gaussian h z) * adjust k = adjust k * diag (gaussian h z) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diag,adjust,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  simp only [realFrame,upper,mul_assoc,hc]

theorem frame_bound {F : ℂ → Mat} {c : ℝ} (hh : 0 < h) (hz : Centered h z)
    (hc : ‖realFrame k F (phase z)‖ ≤ c) :
    ‖realFrame k (upper F h) z‖ ≤ c * Real.exp (2*π*|z.im|) := by
  have hc₀ := (norm_nonneg _).trans hc
  rw [frame_factor,Matrix.norm_le_iff (by positivity)]
  intro i j
  have hg := mul_le_mul ((Matrix.norm_apply_le_norm (realFrame k F (phase z))
    (i := i) (j := j)).trans hc) (gaussian_bound hh hz j) (norm_nonneg _) hc₀
  fin_cases j <;> simpa [diag,Matrix.mul_apply,Fin.sum_univ_two,norm_mul] using hg

theorem norm_apply (B : Mat) (x : Vec) : ‖B *ᵥ x‖ ≤ 2 * ‖B‖ * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have hb (j : Fin 2) : ‖B i j * x j‖ ≤ ‖B‖ * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm B) (norm_le_pi_norm x j)
      (norm_nonneg _) (norm_nonneg _)
  rw [Matrix.mulVec,dotProduct,Fin.sum_univ_two,mul_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))

theorem norm_half (h : ℝ) (z : ℂ) :
    ‖half h z‖ = Real.exp (-(π*z.im)/h) := by
  simp [half,Complex.norm_exp,Complex.mul_re,Complex.mul_im,mul_comm]

theorem half_cancel (h : ℝ) (z : ℂ) :
    ‖half h z‖ * ‖(project h z)⁻¹‖ = ‖half h (conj z)‖ := by
  rw [half_conj,FrameWronskian.norm_reflect,← half_sq,norm_inv,norm_pow,sq]
  have hn := norm_ne_zero_iff.mpr (half_ne h z)
  field_simp

theorem project_small (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖project h z‖ < ε := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((Reflected.radius_tendsto hh).eventually_lt_const hε)
  exact ⟨Y,fun z hz => by rw [Reflected.norm_project]; exact hY _ hz⟩

theorem germ_bound (p : Construction h e s k) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ z.im → ‖realFrame k p.germ (phase z)‖ ≤ c := by
  have hg : AnalyticAt ℂ p.germ 0 :=
    AnalyticAt.pi (f := fun i w => p.germ w i) fun i =>
      AnalyticAt.pi (f := fun j w => p.germ w i j) (p.germ_spec.analytic i)
  have hf : AnalyticAt ℂ (realFrame k p.germ) 0 :=
    analytic_matrix_mul (analytic_matrix_mul analyticAt_const hg) analyticAt_const
  let c := ‖realFrame k p.germ 0‖ + 1
  have hc : ‖realFrame k p.germ 0‖ < c := by unfold c; linarith
  have hb := phase_tendsto.eventually
    ((hf.continuousAt.norm.eventually_lt continuousAt_const hc).filter_mono nhdsWithin_le_nhds)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_comap.mp hb)
  exact ⟨c,Y,(norm_nonneg _).trans_lt hc,fun z hz => (hY _ hz z rfl).le⟩

theorem frame_growth (p : Construction h e s k) (hh : 0 < h) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → Centered h z →
      ‖p.D.F.E z‖ ≤ c * Real.exp (2*π*|z.im|) := by
  obtain ⟨c,Y,hc,hY⟩ := germ_bound p
  obtain ⟨S,hS⟩ := project_small hh p.D.pos
  refine ⟨c,max Y S,hc,fun z hz hcenter => ?_⟩
  obtain ⟨hy,hs⟩ := max_le_iff.mp hz
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at hy hs
    rw [p.D.top z (hS _ hs)]
    exact frame_bound hh hcenter (hY _ hy)
  · rw [abs_of_nonpos hn] at hy hs
    have h₁ := hS (conj z) (by rwa [Complex.conj_im])
    rw [Reflected.norm_project_conj] at h₁
    rw [p.D.bot z h₁,Reflected.mirror,Matrix.norm_map_eq _ _ Complex.norm_conj]
    have h₂ : Centered h (conj z) := by simpa [Centered] using hcenter
    simpa using frame_bound hh h₂ (hY _ (by rwa [Complex.conj_im]))

theorem section_bounds (hu : AnalyticAt ℂ u 0) (hi : FrameSection.Vanishes u) :
    ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ w : ℂ, w ≠ 0 → ‖w‖ < ε →
      ‖u w‖ ≤ c ∧ ‖u w⁻¹‖ ≤ c * ‖w‖ := by
  obtain ⟨g,hg,hg₀,he⟩ := hi
  let f := dslope g 0
  have hf : AnalyticAt ℂ f 0 := hg.dslope 0
  let c := ‖u 0‖ + ‖f 0‖ + 1
  have hu' : ‖u 0‖ < c := by unfold c; linarith [norm_nonneg (f 0)]
  have hf' : ‖f 0‖ < c := by unfold c; linarith [norm_nonneg (u 0)]
  have ha := (hu.continuousAt.norm.eventually_lt continuousAt_const hu').and
    (hf.continuousAt.norm.eventually_lt continuousAt_const hf')
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp (ha.and (eventually_nhdsWithin_iff.mp he))
  refine ⟨c,ε,(norm_nonneg _).trans_lt hu',hε,fun w hw hwe => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hδ (y := w) (by simpa using hwe)
  have heq : w • f w = g w := by simpa [f,hg₀] using sub_smul_dslope g 0 w
  refine ⟨h₁.le,?_⟩
  rw [h₃ hw,← heq,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right h₂.le (norm_nonneg _)

theorem twisted_section (hh : 0 < h) (hu : AnalyticAt ℂ u 0) (hi : FrameSection.Vanishes u) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| →
      ‖half h z‖ * ‖u (project h z)‖ ≤ c * Real.exp (-(π*|z.im|)/h) := by
  obtain ⟨c,ε,hc,hε,hx⟩ := section_bounds hu hi
  obtain ⟨Y,hY⟩ := project_small hh hε
  refine ⟨c,Y,hc,fun z hz => ?_⟩
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at hz ⊢
    rw [← norm_half,mul_comm]
    exact mul_le_mul_of_nonneg_right (hx _ (project_ne h z) (hY _ hz)).1 (norm_nonneg _)
  · rw [abs_of_nonpos hn] at hz ⊢
    have h₁ := hY (conj z) (by rwa [Complex.conj_im])
    rw [Reflected.norm_project_conj] at h₁
    have h₂ := (hx _ (inv_ne_zero (project_ne h z)) h₁).2
    rw [inv_inv] at h₂
    apply (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)).trans_eq
    rw [mul_left_comm,half_cancel,norm_half,Complex.conj_im]

def lift (p : Construction h e s k) (u : ℂ → Vec) (z : ℂ) :=
  half h z • p.D.F.pullback u z

variable (p : Construction h e s k)

theorem lift_analytic (hu : FrameSection.Regular p.D.atlas u) (z : ℂ) :
    AnalyticAt ℂ (lift p u) z :=
  (half_analytic _ _).smul (p.D.analytic_pullback p.N.freq p.N.entire hu z)

theorem lift_ne (hu : ∀ z, u z ≠ 0) (z : ℂ) : lift p u z ≠ 0 :=
  smul_ne_zero (half_ne _ _) (p.D.F.pullback_ne hu z)

theorem lift_input (u : ℂ → Vec) (z : ℂ) :
    lift p u (z+h) = -realTransfer e s k z *ᵥ lift p u z := by
  rw [lift,half_shift p.N.freq,p.D.F.pullback_shift p.N.freq,lift,
    Matrix.mulVec_smul,neg_mulVec,neg_smul,smul_neg]

/-- The full rate at the two ends, with no smallness restriction on h. -/
theorem end_decay (hh : 0 < h) (hu : FrameSection.Regular p.D.atlas u)
    (hi : FrameSection.Vanishes u) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → Centered h z →
      ‖lift p u z‖ ≤ c * Real.exp (-(π/h - 2*π)*|z.im|) := by
  obtain ⟨a,R,ha,hR⟩ := frame_growth p hh
  obtain ⟨b,S,hb,hS⟩ := twisted_section hh (p.D.analytic_zero hu) hi
  refine ⟨2*a*b,max R S,by positivity,fun z hz hc => ?_⟩
  obtain ⟨hr,hs⟩ := max_le_iff.mp hz
  rw [lift,SmoothCylinder.Frame.pullback,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_apply _ _) (norm_nonneg _)).trans
  calc
    _ = 2 * ‖p.D.F.E z‖ * (‖half h z‖ * ‖u (project h z)‖) := by ring
    _ ≤ 2 * (a * Real.exp (2*π*|z.im|)) * (b * Real.exp (-(π*|z.im|)/h)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hR z hr hc) (by norm_num)) (hS z hs)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show -(π/h - 2*π)*|z.im| = 2*π*|z.im| + -(π*|z.im|)/h by ring,Real.exp_add]
      ring

theorem strip_decay (hh : 0 < h) (hu : FrameSection.Regular p.D.atlas u)
    (hi : FrameSection.Vanishes u) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℂ, |y.im| ≤ h →
      ‖lift p u (point h y)‖ ≤ c * Real.exp (-(π/h - 2*π)*|y.re|) := by
  obtain ⟨a,R,ha,hR⟩ := end_decay p hh hu hi
  let f (y : ℂ) := ‖lift p u (point h y)‖ / Real.exp (-(π/h - 2*π)*|y.re|)
  have hcont : Continuous (lift p u) := continuous_iff_continuousAt.mpr
    fun z => (lift_analytic p hu z).continuousAt
  have hf : Continuous f := by
    unfold f point
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    exact fun _ => (Real.exp_pos _).ne'
  obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : ℂ) (R+h)).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max a b,lt_of_lt_of_le ha (le_max_left _ _),fun y hy => ?_⟩
  rcases le_total R |y.re| with hr|hr
  · have hn := hR _ (by rwa [point_im]) (point_centered hy)
    rw [point_im] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm : y ∈ Metric.closedBall (0 : ℂ) (R+h) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr hy)
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((le_abs_self (f y)).trans ((hb y hm).trans (le_max_right _ _)))

theorem strip_five (hh : 0 < h) (hs : h < 1/8) (hu : FrameSection.Regular p.D.atlas u)
    (hi : FrameSection.Vanishes u) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℂ, |y.im| ≤ h →
      ‖lift p u (point h y)‖ ≤ c * Real.exp (-(5*π)*|y.re|) := by
  obtain ⟨c,hc,he⟩ := strip_decay p hh hu hi
  have hπ : 8*π ≤ π/h := by
    rw [le_div_iff₀ hh]
    nlinarith [Real.pi_pos]
  refine ⟨c,hc,fun y hy => (he y hy).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))) hc.le)⟩
  linarith [Real.pi_pos]

end CriticalAMO.AntiDecay
