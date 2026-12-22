module

public import AA_AntiDecayHarper

/-! # The full Harper half-line for all frequencies below one

Use a half-step, not a full step, for the growth estimate. The second
component supplies the other half of the translated first-component
strip. With this center the potential is real and has the good sign.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix hiding diag
open SmoothCylinder hiding upper
open MeasureTheory Filter GaussianEnd RealUpper Monodromy HalfShift
open Tangent (Mat)
open FrameSection (Vec)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate Real

variable {h e k : ℝ} {s z : ℂ} {u : ℂ → Vec}

def Narrow (h : ℝ) (z : ℂ) : Prop := |z.re - (1+h)/2| ≤ h/2

theorem point_narrow {y : ℂ} (hy : |y.im| ≤ h/2) : Narrow h (point h y) := by
  simpa [Narrow,sub_right_comm] using hy

theorem tight_exponent_bound (hh : 0 < h) (hz : Narrow h z) :
    |(exponent h z).re| ≤ π*|z.im| := by
  rw [exponent_re,abs_div,abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos hh,div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*π*|z.im|)).trans_eq (by ring)

theorem tight_gaussian_bound (hh : 0 < h) (hz : Narrow h z) (i : Fin 2) :
    ‖(diag (gaussian h z)) i i‖ ≤ Real.exp (π*|z.im|) := by
  have ha := tight_exponent_bound hh hz
  fin_cases i <;> simp [diag,gaussian,Complex.norm_exp,← Real.exp_neg]
  · exact (le_abs_self _).trans ha
  · exact (neg_le_abs _).trans ha

theorem tight_frame_bound {F : ℂ → Mat} {c : ℝ} (hh : 0 < h) (hz : Narrow h z)
    (hc : ‖realFrame k F (phase z)‖ ≤ c) :
    ‖realFrame k (upper F h) z‖ ≤ c * Real.exp (π*|z.im|) := by
  have hc₀ := (norm_nonneg _).trans hc
  rw [frame_factor,Matrix.norm_le_iff (by positivity)]
  intro i j
  have hg := mul_le_mul ((Matrix.norm_apply_le_norm (realFrame k F (phase z))
    (i := i) (j := j)).trans hc) (tight_gaussian_bound hh hz j) (norm_nonneg _) hc₀
  fin_cases j <;> simpa [diag,Matrix.mul_apply,Fin.sum_univ_two,norm_mul] using hg

theorem tight_frame_growth (p : Construction h e s k) (hh : 0 < h) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → Narrow h z →
      ‖p.D.F.E z‖ ≤ c * Real.exp (π*|z.im|) := by
  obtain ⟨c,Y,hc,hY⟩ := germ_bound p
  obtain ⟨S,hS⟩ := project_small hh p.D.pos
  refine ⟨c,max Y S,hc,fun z hz hcenter => ?_⟩
  obtain ⟨hy,hs⟩ := max_le_iff.mp hz
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at hy hs
    rw [p.D.top z (hS _ hs)]
    exact tight_frame_bound hh hcenter (hY _ hy)
  · rw [abs_of_nonpos hn] at hy hs
    have h₁ := hS (conj z) (by rwa [Complex.conj_im])
    rw [Reflected.norm_project_conj] at h₁
    rw [p.D.bot z h₁,Reflected.mirror,Matrix.norm_map_eq _ _ Complex.norm_conj]
    have h₂ : Narrow h (conj z) := by simpa [Narrow] using hcenter
    simpa using tight_frame_bound hh h₂ (hY _ (by rwa [Complex.conj_im]))

variable (p : Construction h e s k)

theorem tight_end_decay (hh : 0 < h) (hu : FrameSection.Regular p.D.atlas u)
    (hi : FrameSection.Vanishes u) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → Narrow h z →
      ‖lift p u z‖ ≤ c * Real.exp (-(π/h - π)*|z.im|) := by
  obtain ⟨a,R,ha,hR⟩ := tight_frame_growth p hh
  obtain ⟨b,S,hb,hS⟩ := twisted_section hh (p.D.analytic_zero hu) hi
  refine ⟨2*a*b,max R S,by positivity,fun z hz hc => ?_⟩
  obtain ⟨hr,hs⟩ := max_le_iff.mp hz
  rw [lift,SmoothCylinder.Frame.pullback,norm_smul]
  apply (mul_le_mul_of_nonneg_left (norm_apply _ _) (norm_nonneg _)).trans
  calc
    _ = 2 * ‖p.D.F.E z‖ * (‖half h z‖ * ‖u (project h z)‖) := by ring
    _ ≤ 2 * (a * Real.exp (π*|z.im|)) * (b * Real.exp (-(π*|z.im|)/h)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hR z hr hc) (by norm_num)) (hS z hs)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show -(π/h - π)*|z.im| = π*|z.im| + -(π*|z.im|)/h by ring,Real.exp_add]
      ring

theorem tight_strip_decay (hh : 0 < h) (hu : FrameSection.Regular p.D.atlas u)
    (hi : FrameSection.Vanishes u) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : ℂ, |y.im| ≤ h/2 →
      ‖lift p u (point h y)‖ ≤ c * Real.exp (-(π/h - π)*|y.re|) := by
  obtain ⟨a,R,ha,hR⟩ := tight_end_decay p hh hu hi
  let f (y : ℂ) := ‖lift p u (point h y)‖ / Real.exp (-(π/h - π)*|y.re|)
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
  · have hn := hR _ (by rwa [point_im]) (point_narrow hy)
    rw [point_im] at hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hm : y ∈ Metric.closedBall (0 : ℂ) (R+h) := by
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hr (by linarith))
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((le_abs_self (f y)).trans ((hb y hm).trans (le_max_right _ _)))

variable (q : Construction h e s 0)

def center (u : ℂ → Vec) (z : ℂ) := first q u 1 (z + pt 0 (h/2))

theorem center_entire (hu : FrameSection.Regular q.D.atlas u) :
    Differentiable ℂ (center q u) :=
  (first_entire q hu 1).comp (differentiable_id.add_const _)

theorem center_strip (hh : 0 < h) (hs : h < 1) (hs' : s^2 = 1)
    (hu : FrameSection.Regular q.D.atlas u) (hi : FrameSection.Vanishes u) :
    ∃ C, OnStrip (center q u) (-h) h C (π/h-π) := by
  obtain ⟨c,_,hc⟩ := tight_strip_decay q hh hu hi
  have hn : ‖s‖ = 1 := by
    have hsq : ‖s‖^2 = 1 := by rw [← norm_pow,hs',norm_one]
    nlinarith [norm_nonneg s]
  let C := 2 * ‖base 0‖ * c
  have hb (y : ℂ) (hy : |y.im| ≤ h/2) (i : Fin 2) :
      ‖wave q u 1 y i‖ ≤ C * Real.exp (-(π/h-π)*|y.re|) := by
    apply (norm_le_pi_norm (wave q u 1 y) i).trans
    rw [wave,one_mulVec]
    refine (norm_apply _ _).trans ?_
    unfold C
    rw [mul_assoc (2 * ‖base 0‖)]
    exact mul_le_mul_of_nonneg_left (hc y hy) (by positivity)
  have hr : 0 < π/h-π := by
    rw [sub_pos,lt_div_iff₀ hh]; nlinarith [Real.pi_pos]
  refine ⟨C,hr,fun z _ => center_entire q hu z,?_⟩
  intro z hz
  rw [Set.uIcc_of_le (by linarith : -h ≤ h),Set.mem_Icc] at hz
  let y := z + pt 0 (h/2)
  change ‖first q u 1 y‖ ≤ _
  rcases le_total z.im 0 with hm|hp
  · have hy : |y.im| ≤ h/2 := by simp only [y,Complex.add_im,pt_im,abs_le]; constructor <;> linarith
    simpa only [y,Complex.add_re,pt_re,add_zero] using! hb y hy 0
  · have hy : |(y + pt 0 (-h)).im| ≤ h/2 := by
      simp only [y,Complex.add_im,pt_im,abs_le]; constructor <;> linarith
    have h₁ := hb _ hy 1
    rw [(harper_system q u y).2,norm_mul,hn,one_mul] at h₁
    simpa only [y,Complex.add_re,pt_re,add_zero] using h₁

theorem center_eq (hs : s^2 = 1) (u : ℂ → Vec) (x : ℝ) :
    Harper.difference h (h/2) e (center q u) x = 0 := by
  let y := (x:ℂ) + pt 0 (h/2)
  have hw := (harper_system q u (y + pt 0 h)).2
  rw [succ_prev] at hw
  have hx := (harper_system q u y).1
  rw [hw,← mul_assoc,← sq,hs,one_mul] at hx
  have hp (t : ℝ) : pt x t + pt 0 (h/2) = y + pt 0 t := by
    rw [← pt_add]; unfold y; ring
  rw [Harper.difference,Harper.coeff,center,center,center,hp,hp,hx,sub_add_cancel]
  exact sub_self _

theorem midline_zero {f : ℂ → ℂ} {d C : ℝ} (hh : 0 < h) (he : -2 ≤ e)
    (hf : OnStrip f (-h) h C d) (hsol : ∀ x : ℝ, Harper.difference h (h/2) e f x = 0) :
    ∀ x : ℝ, f x = 0 := by
  let E := Harper.coeff h (h/2) e
  have hl : Integrable (fun x : ℝ => conj (f x) * f (pt x (-h))) := by
    simpa using hf.integrable_pair (t := -h) (by simp [abs_of_pos hh]) (weight_one _)
  have hr : Integrable (fun x : ℝ => conj (f x) * f (pt x h)) := by
    simpa using hf.integrable_pair (abs_of_pos hh).le (weight_one _)
  have hd : Integrable (fun x : ℝ => E x * (↑(‖f x‖^2) : ℂ)) := by
    apply (hl.add hr).congr
    apply MeasureTheory.ae_of_all
    intro x
    have hx : f (pt x (-h)) + f (pt x h) = E x * f x := sub_eq_zero.mp (hsol x)
    dsimp only
    rw [Pi.add_apply,← mul_add,hx,Complex.ofReal_pow,← Complex.conj_mul']
    ring
  refine hf.kernel_eq_zero (abs_of_pos hh).le (weight_one _) (c := 0) (γ := 1)
    (L := 2) le_rfl (by linarith [hf.rate]) le_rfl (by norm_num) (by norm_num)
    (fun _ => by simp) hd ?_ ?_
  · intro x
    simp only [E,Harper.coeff_re,Complex.ofReal_re,show h - 2*(h/2) = 0 by ring,
      mul_zero,Real.cos_zero,one_mul,show HalfShift.potential 0 x = 2 by norm_num [HalfShift.potential]]
    linarith [potential_lower (2*π) x]
  intro x
  rw [one_mul]
  exact hsol x

theorem all_framed (hh : 0 < h) (hs : h < 1) (he : -2 ≤ e) (ha : s^2 = 1) :
    CriticalAMO.Frame.Framed q.D.atlas := by
  apply (q.D.dichotomy q.N.freq q.N.entire).resolve_left
  rintro ⟨u,n,hu,hn,h₁,hi⟩
  obtain ⟨C,hC⟩ := center_strip q hh hs ha hu (hi.vanishes h₁)
  have hc := real_zero (center_entire q hu) (midline_zero hh he hC (center_eq q ha u))
  have hf (z : ℂ) : first q u 1 z = 0 := by
    simpa only [center,sub_add_cancel] using hc (z-pt 0 (h/2))
  have hw := (harper_system q u (0 + pt 0 h)).2
  rw [succ_prev,hf,mul_zero] at hw
  apply wave_ne q hn (L := 1) (by simp) 0
  funext i
  fin_cases i
  · exact hf 0
  · exact hw

end CriticalAMO.AntiDecay
