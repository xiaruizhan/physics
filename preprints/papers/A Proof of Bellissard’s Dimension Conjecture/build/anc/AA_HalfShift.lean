module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Moving a contour to the midpoint of a difference step

The horizontal strip argument of ReviewHalfPlane §1.  Conjugation in
the integrand must be Schwarz reflection, not pointwise conjugation.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.HalfShift
open Complex (I)
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

def pt (x y : ℝ) : ℂ := x + y * I

@[simp] theorem pt_re (x y : ℝ) : (pt x y).re = x := by simp [pt]
@[simp] theorem pt_im (x y : ℝ) : (pt x y).im = y := by simp [pt]
@[simp] theorem pt_zero (x : ℝ) : pt x 0 = x := by simp [pt]
@[simp] theorem conj_pt (x y : ℝ) : conj (pt x y) = pt x (-y) := by simp [pt]

variable {f : ℂ → ℂ} {a b C d : ℝ}

theorem integrable_exp_abs (hd : 0 < d) :
    Integrable (fun x : ℝ => Real.exp (-d * |x|)) := by
  have hl : IntegrableOn (fun x : ℝ => Real.exp (-d * |x|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic hd 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  have hr : IntegrableOn (fun x : ℝ => Real.exp (-d * |x|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]
  simpa using hl.union hr

structure OnStrip (f : ℂ → ℂ) (a b C d : ℝ) : Prop where
  rate : 0 < d
  holo : ∀ z : ℂ, z.im ∈ uIcc a b → DifferentiableAt ℂ f z
  bound : ∀ z : ℂ, z.im ∈ uIcc a b → ‖f z‖ ≤ C * Real.exp (-d * |z.re|)

theorem OnStrip.line_continuous (h : OnStrip f a b C d) {y : ℝ} (hy : y ∈ uIcc a b) :
    Continuous (fun x : ℝ => f (pt x y)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (h.holo (pt x y) (by simpa using hy)).continuousAt.comp (f := fun t => pt t y)
    (show ContinuousAt (fun t => pt t y) x by unfold pt; fun_prop)

theorem OnStrip.integrable (h : OnStrip f a b C d) {y : ℝ} (hy : y ∈ uIcc a b) :
    Integrable (fun x : ℝ => f (pt x y)) := by
  have hc := h.line_continuous hy
  apply ((integrable_exp_abs h.rate).const_mul C).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun x => by simpa using h.bound (pt x y) (by simpa using hy)

theorem OnStrip.vertical (h : OnStrip f a b C d) {l : Filter ℝ}
    (hl : Tendsto abs l atTop) :
    Tendsto (fun x : ℝ => ∫ y : ℝ in a..b, f (pt x y)) l (𝓝 0) := by
  have ht := ((Real.tendsto_exp_atBot.comp
    (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr h.rate))).const_mul C).mul_const |b - a|
  simp only [Function.comp_def, mul_zero, zero_mul] at ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) ?_
  intro x
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa using h.bound (pt x y) (by simpa using uIoc_subset_uIcc hy)

/-- No order assumption on the two heights. -/
theorem OnStrip.shift (h : OnStrip f a b C d) :
    (∫ x : ℝ, f (pt x a)) = ∫ x : ℝ, f (pt x b) := by
  have ha := intervalIntegral_tendsto_integral (h.integrable left_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hb := intervalIntegral_tendsto_integral (h.integrable right_mem_uIcc)
    tendsto_neg_atTop_atBot tendsto_id
  have hr := (h.vertical tendsto_abs_atTop_atTop).const_mul I
  have hl := ((h.vertical tendsto_abs_atBot_atTop).comp tendsto_neg_atTop_atBot).const_mul I
  have ht := (((ha.sub hb).add hr).sub hl)
  simp only [mul_zero, add_zero, sub_zero] at ht
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr ?_)
  intro T
  have hd := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (pt (-T) a) (pt T b) (by
      intro z hz
      exact (h.holo z (by simpa only [mem_preimage, pt_im] using hz.2)).differentiableWithinAt)
  symm
  simp only [pt_re, pt_im, smul_eq_mul] at hd
  exact hd

variable {u p : ℂ → ℂ} {H t K : ℝ}

structure Weight (p : ℂ → ℂ) (a K : ℝ) : Prop where
  holo : ∀ z : ℂ, z.im ∈ uIcc 0 a → DifferentiableAt ℂ p z
  bound : ∀ z : ℂ, z.im ∈ uIcc 0 a → ‖p z‖ ≤ K

theorem weight_one (a : ℝ) : Weight (fun _ => 1) a 1 :=
  ⟨fun _ _ => differentiableAt_const _, fun _ _ => (norm_one (α := ℂ)).le⟩

def pairing (u p : ℂ → ℂ) (t : ℝ) (z : ℂ) : ℂ :=
  conj (u (conj z)) * p z * u (z + pt 0 t)

theorem pt_add (x y t : ℝ) : pt x y + pt 0 t = pt x (y+t) := by
  apply Complex.ext <;> simp

private theorem heights {y : ℝ} (ha : |a| ≤ H) (ht : |t| ≤ H)
    (hat : |a+t| ≤ H) (hy : y ∈ uIcc 0 a) :
    -y ∈ uIcc (-H) H ∧ y+t ∈ uIcc (-H) H := by
  rw [uIcc_of_le (neg_le_self (le_trans (abs_nonneg _) ha))]
  rw [abs_le] at ha ht hat
  rcases mem_uIcc.mp hy with hy | hy <;> simp only [mem_Icc] <;>
    constructor <;> constructor <;> linarith

theorem OnStrip.pairing (hu : OnStrip u (-H) H C d) (hp : Weight p a K)
    (ha : |a| ≤ H) (ht : |t| ≤ H) (hat : |a+t| ≤ H) :
    OnStrip (HalfShift.pairing u p t) 0 a (C*K*C) (d+d) := by
  have hm (z : ℂ) (hz : z.im ∈ uIcc 0 a) :
      (conj z).im ∈ uIcc (-H) H ∧ (z + pt 0 t).im ∈ uIcc (-H) H := by
    simpa using heights ha ht hat hz
  refine ⟨add_pos hu.rate hu.rate, ?_, ?_⟩
  · intro z hz
    have hl := differentiableAt_conj_conj_iff.mpr (hu.holo _ (hm z hz).1)
    have hr := (hu.holo _ (hm z hz).2).comp (f := fun z => z + pt 0 t) z
      (differentiableAt_id.add_const _)
    exact (hl.mul (hp.holo _ hz)).mul hr
  · intro z hz
    have hl := hu.bound _ (hm z hz).1
    have hr := hu.bound _ (hm z hz).2
    simp only [Complex.conj_re, Complex.add_re, pt_re, add_zero] at hl hr
    have hx := mul_le_mul_of_nonneg_left (hp.bound _ hz) (norm_nonneg (u (conj z)))
    have hk := le_trans (norm_nonneg _) (hp.bound _ hz)
    have hb := hx.trans (mul_le_mul_of_nonneg_right hl hk)
    simp only [HalfShift.pairing, norm_mul, Complex.norm_conj]
    refine (mul_le_mul hb hr (norm_nonneg _) (le_trans (by positivity) hb)).trans_eq ?_
    rw [neg_add, add_mul (-d), Real.exp_add]
    ring

theorem OnStrip.pair_shift (hu : OnStrip u (-H) H C d) (hp : Weight p a K)
    (ha : |a| ≤ H) (ht : |t| ≤ H) (hat : |a+t| ≤ H) :
    (∫ x : ℝ, conj (u x) * p x * u (pt x t)) =
      ∫ x : ℝ, conj (u (pt x (-a))) * p (pt x a) * u (pt x (a+t)) := by
  have he := (hu.pairing hp ha ht hat).shift
  simp only [HalfShift.pairing, conj_pt, pt_add, neg_zero, zero_add] at he
  simpa only [pt_zero] using he

theorem abs_half_le (ht : |t| ≤ H) : |t/2| ≤ H := by
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [abs_nonneg t]

/-- For a signed step t, move to height -t/2. The coefficient is
evaluated on the contour opposite to the argument of the squared norm. -/
theorem OnStrip.half_shift_weighted (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K) :
    (∫ x : ℝ, conj (u x) * p x * u (pt x t)) =
      ∫ x : ℝ, p (pt x (-(t/2))) * (↑(‖u (pt x (t/2))‖ ^ 2) : ℂ) := by
  have hhalf := abs_half_le ht
  have hsum : -(t/2) + t = t/2 := by ring
  rw [hu.pair_shift hp (by rwa [abs_neg]) ht (by rwa [hsum]), hsum, neg_neg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

theorem OnStrip.half_shift (hu : OnStrip u (-H) H C d) (ht : |t| ≤ H) :
    (∫ x : ℝ, conj (u x) * u (pt x t)) =
      ∫ x : ℝ, (↑(‖u (pt x (t/2))‖ ^ 2) : ℂ) := by
  simpa using hu.half_shift_weighted ht (weight_one _)

theorem OnStrip.norm_midline (hu : OnStrip u (-H) H C d) (ha : |a| ≤ H) :
    (∫ x : ℝ, (↑(‖u x‖ ^ 2) : ℂ)) =
      ∫ x : ℝ, conj (u (pt x (-a))) * u (pt x a) := by
  have h0 : |(0:ℝ)| ≤ H := by rw [abs_zero]; exact le_trans (abs_nonneg _) ha
  simpa [Complex.conj_mul'] using
    hu.pair_shift (weight_one _) ha h0 (by rwa [add_zero])

theorem OnStrip.integrable_sq (hu : OnStrip u (-H) H C d) (ha : |a| ≤ H) :
    Integrable (fun x : ℝ => ‖u (pt x a)‖ ^ 2) := by
  have hm : a ∈ uIcc (-H) H := mem_uIcc.mpr (.inl (abs_le.mp ha))
  have hm' := (hu.integrable hm).norm.aestronglyMeasurable
  refine ((integrable_exp_abs (add_pos hu.rate hu.rate)).const_mul (C*C)).mono'
    (by simp only [sq]; exact hm'.mul hm') ?_
  apply ae_of_all
  intro x
  have hb : ‖u (pt x a)‖ ≤ C * Real.exp (-d * |x|) := by
    simpa using hu.bound (pt x a) (by simpa using hm)
  rw [Real.norm_of_nonneg (sq_nonneg _), sq, neg_add, add_mul (-d), Real.exp_add]
  exact (mul_self_le_mul_self (norm_nonneg _) hb).trans_eq (by ring)

theorem OnStrip.integrable_mass (hu : OnStrip u (-H) H C d) (hH : 0 ≤ H) :
    Integrable (fun x : ℝ => ‖u x‖ ^ 2) := by
  simpa only [pt_zero] using hu.integrable_sq (a := 0) (by rwa [abs_zero])

/-- The kinetic part of the energy dominates twice the mass. -/
theorem OnStrip.twice_mass_le (hu : OnStrip u (-H) H C d) (ha : |a| ≤ H) :
    2 * (∫ x : ℝ, ‖u x‖ ^ 2) ≤
      (∫ x : ℝ, ‖u (pt x (-a))‖ ^ 2) + ∫ x : ℝ, ‖u (pt x a)‖ ^ 2 := by
  have hm := congrArg norm (hu.norm_midline ha)
  rw [integral_complex_ofReal, Complex.norm_real, Real.norm_of_nonneg
    (integral_nonneg (fun x => sq_nonneg _))] at hm
  have han := hu.integrable_sq (a := -a) (by rwa [abs_neg])
  rw [hm, ← integral_add han (hu.integrable_sq ha)]
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by norm_num :
      (0:ℝ) ≤ 2)).trans ?_
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg ?_ (han.add (hu.integrable_sq ha)) ?_
  · exact ae_of_all _ fun x => mul_nonneg (by norm_num) (norm_nonneg _)
  · apply ae_of_all
    intro x
    simp only [norm_mul, Complex.norm_conj]
    nlinarith [sq_nonneg (‖u (pt x (-a))‖ - ‖u (pt x a)‖)]

/-- The position part of the comparison energy; use c = 2π in (R1). -/
def potential (c x : ℝ) := Real.exp (c*x) + Real.exp (-(c*x))

theorem potential_lower (c x : ℝ) : 2 ≤ potential c x := by
  unfold potential
  linarith [Real.add_one_le_exp (c*x), Real.add_one_le_exp (-(c*x))]

theorem potential_upper {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    potential c x ≤ 2 * Real.exp (c*|x|) := by
  rw [two_mul]
  exact add_le_add (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self x) hc))
    (Real.exp_le_exp.mpr (by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs x) hc))

theorem OnStrip.integrable_potential (hu : OnStrip u (-H) H C d) (hH : 0 ≤ H)
    {c : ℝ} (hc : 0 ≤ c) (hcd : c < 2*d) :
    Integrable (fun x : ℝ => potential c x * ‖u x‖ ^ 2) := by
  have h0 : (0:ℝ) ∈ uIcc (-H) H := mem_uIcc.mpr (.inl ⟨neg_nonpos.mpr hH, hH⟩)
  have hi := hu.integrable_mass hH
  have hq : Continuous (potential c) := by unfold potential; fun_prop
  refine ((integrable_exp_abs (sub_pos.mpr hcd)).const_mul (2*C^2)).mono'
    (hq.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  have hb : ‖u x‖ ≤ C * Real.exp (-d * |x|) := by
    simpa using hu.bound (pt x 0) (by simpa using h0)
  have hq0 := (show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower c x)
  have ht := mul_le_mul (potential_upper hc x)
    (mul_self_le_mul_self (norm_nonneg _) hb) (by positivity) (by positivity)
  rw [Real.norm_of_nonneg (mul_nonneg hq0 (sq_nonneg _)), sq ‖u _‖]
  refine ht.trans_eq ?_
  rw [show -(2*d-c) * |x| = c*|x| + (-d*|x| + -d*|x|) by ring,
    Real.exp_add, Real.exp_add]
  ring

/-- The unperturbed comparison form H at a signed half-step a. -/
def energy (u : ℂ → ℂ) (a c : ℝ) :=
  (∫ x : ℝ, ‖u (pt x (-a))‖ ^ 2) + (∫ x : ℝ, ‖u (pt x a)‖ ^ 2) +
    ∫ x : ℝ, potential c x * ‖u x‖ ^ 2

theorem OnStrip.four_mass_le (hu : OnStrip u (-H) H C d) (ha : |a| ≤ H)
    {c : ℝ} (hc : 0 ≤ c) (hcd : c < 2*d) :
    4 * (∫ x : ℝ, ‖u x‖ ^ 2) ≤ energy u a c := by
  have hH := (abs_nonneg a).trans ha
  have hi := hu.integrable_mass hH
  rw [energy, show (4:ℝ) = 2+2 by norm_num, add_mul]
  refine add_le_add (hu.twice_mass_le ha) ?_
  rw [← integral_const_mul]
  exact integral_mono (hi.const_mul _) (hu.integrable_potential hH hc hcd)
    fun x => mul_le_mul_of_nonneg_right (potential_lower _ _) (sq_nonneg _)

theorem OnStrip.integrable_pair (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K) :
    Integrable (fun x : ℝ => conj (u x) * p x * u (pt x t)) := by
  have hhalf := abs_half_le ht
  have hb := hu.pairing hp (by rwa [abs_neg]) ht
    (by rwa [show -(t/2) + t = t/2 by ring])
  have hi := hb.integrable left_mem_uIcc
  simp only [HalfShift.pairing, conj_pt, pt_add, neg_zero, zero_add] at hi
  simpa only [pt_zero] using hi

/-- Full line integral of the difference form in ReviewHalfPlane §1.
Here p and E already include the chosen imaginary translation of the
coefficient line. The diagonal term does not move. -/
theorem OnStrip.form_eq (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K) {E : ℂ → ℂ}
    (hE : Integrable (fun x : ℝ => E x * (↑(‖u x‖ ^ 2) : ℂ))) :
    (∫ x : ℝ, conj (u x) *
        (u (pt x (-t)) + p x * u (pt x t) - E x * u x)) =
      (∫ x : ℝ, (↑(‖u (pt x (-(t/2)))‖ ^ 2) : ℂ)) +
      (∫ x : ℝ, p (pt x (-(t/2))) * (↑(‖u (pt x (t/2))‖ ^ 2) : ℂ)) -
      ∫ x : ℝ, E x * (↑(‖u x‖ ^ 2) : ℂ) := by
  have ht' : |-t| ≤ H := by rwa [abs_neg]
  have hi : Integrable (fun x : ℝ => conj (u x) * u (pt x (-t))) := by
    simpa using hu.integrable_pair ht' (weight_one _)
  have hj := hu.integrable_pair ht hp
  have hm := hu.half_shift ht'
  rw [neg_div] at hm
  have hs := integral_sub (hi.add hj) hE
  simp only [Pi.add_apply] at hs
  rw [← hm, ← hu.half_shift_weighted ht hp, ← integral_add hi hj, ← hs]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

theorem OnStrip.integrable_shifted_pair (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K) :
    Integrable (fun x : ℝ => p (pt x (-(t/2))) * (↑(‖u (pt x (t/2))‖ ^ 2) : ℂ)) := by
  have hhalf := abs_half_le ht
  have hb := hu.pairing hp (by rwa [abs_neg]) ht
    (by rwa [show -(t/2) + t = t/2 by ring])
  refine (hb.integrable right_mem_uIcc).congr (ae_of_all _ fun x => ?_)
  simp only [HalfShift.pairing, conj_pt, neg_neg, pt_add, show -(t/2) + t = t/2 by ring]
  rw [Complex.ofReal_pow, ← Complex.conj_mul']
  ring

private theorem real_weighted {m : ℝ → ℝ} {q : ℝ → ℂ}
    (hi : Integrable (fun x : ℝ => q x * (↑(m x) : ℂ))) :
    Integrable (fun x : ℝ => (q x).re * m x) ∧
      (∫ x : ℝ, q x * (↑(m x) : ℂ)).re = ∫ x : ℝ, (q x).re * m x := by
  have h : Integrable (fun x : ℝ => (q x * (↑(m x) : ℂ)).re) := hi.re
  have h' : (∫ x : ℝ, (q x * (↑(m x) : ℂ)).re) =
      (∫ x : ℝ, q x * (↑(m x) : ℂ)).re := integral_re hi
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h h'
  exact ⟨h, h'.symm⟩

theorem OnStrip.integrable_diagonal (hu : OnStrip u (-H) H C d) (hH : 0 ≤ H)
    {c B : ℝ} (hc : 0 ≤ c) (hcd : c < 2*d) {E : ℂ → ℂ}
    (hEc : Continuous (fun x : ℝ => E x))
    (hEb : ∀ x : ℝ, ‖E x‖ ≤ B * potential c x) :
    Integrable (fun x : ℝ => E x * (↑(‖u x‖ ^ 2) : ℂ)) := by
  have hi := hu.integrable_mass hH
  have hi' : Integrable (fun x : ℝ => (↑(‖u x‖ ^ 2) : ℂ)) := hi.ofReal
  refine ((hu.integrable_potential hH hc hcd).const_mul B).mono'
    (hEc.aestronglyMeasurable.mul hi'.aestronglyMeasurable) ?_
  apply ae_of_all
  intro x
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hEb x) (sq_nonneg _)

/-- The real-part estimate (R1), with the margin and the constant loss
specified separately. This is coercive when L < 4γ. -/
theorem OnStrip.coercive (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K)
    {c γ L : ℝ} (hc : 0 ≤ c) (hcd : c < 2*d)
    (hγ : γ ≤ 1) (hL : 0 ≤ L)
    (hpγ : ∀ x : ℝ, γ ≤ (p (pt x (-(t/2)))).re)
    {E : ℂ → ℂ} (hE : Integrable (fun x : ℝ => E x * (↑(‖u x‖ ^ 2) : ℂ)))
    (hEγ : ∀ x : ℝ, (E x).re ≤ L - γ * potential c x) :
    (γ - L/4) * energy u (t/2) c ≤
      (∫ x : ℝ, conj (u x) *
        (u (pt x (-t)) + p x * u (pt x t) - E x * u x)).re := by
  have hhalf := abs_half_le ht
  have hH := (abs_nonneg t).trans ht
  have hi := hu.integrable_mass hH
  have hv := hu.integrable_potential hH hc hcd
  have hpw := real_weighted (hu.integrable_shifted_pair ht hp)
  have hew := real_weighted hE
  have hleft := mul_le_mul_of_nonneg_right hγ
    (integral_nonneg (μ := volume) (fun x : ℝ => sq_nonneg ‖u (pt x (-(t/2)))‖))
  have hright := integral_mono ((hu.integrable_sq hhalf).const_mul γ) hpw.1
    (fun x => mul_le_mul_of_nonneg_right (hpγ x) (sq_nonneg _))
  rw [integral_const_mul] at hright
  have hdiag := integral_mono hew.1 ((hi.const_mul L).sub (hv.const_mul γ)) (by
    intro x
    simp only [Pi.sub_apply]
    rw [← mul_assoc, ← sub_mul]
    exact mul_le_mul_of_nonneg_right (hEγ x) (sq_nonneg _))
  simp only [Pi.sub_apply] at hdiag
  rw [integral_sub (hi.const_mul L) (hv.const_mul γ), integral_const_mul,
    integral_const_mul] at hdiag
  have hmass := mul_le_mul_of_nonneg_left (hu.four_mass_le hhalf hc hcd) hL
  rw [hu.form_eq ht hp hE, Complex.sub_re, Complex.add_re, integral_complex_ofReal,
    Complex.ofReal_re, hpw.2, hew.2]
  unfold energy at hmass ⊢
  linarith only [hleft, hright, hdiag, hmass]

/-- The scalar homogeneous difference equation has no nonzero decaying
solution on the central line when the coercivity margin is positive. -/
theorem OnStrip.kernel_eq_zero (hu : OnStrip u (-H) H C d)
    (ht : |t| ≤ H) (hp : Weight p (-(t/2)) K)
    {c γ L : ℝ} (hc : 0 ≤ c) (hcd : c < 2*d)
    (hγ : γ ≤ 1) (hL : 0 ≤ L) (hpos : L < 4*γ)
    (hpγ : ∀ x : ℝ, γ ≤ (p (pt x (-(t/2)))).re)
    {E : ℂ → ℂ} (hE : Integrable (fun x : ℝ => E x * (↑(‖u x‖ ^ 2) : ℂ)))
    (hEγ : ∀ x : ℝ, (E x).re ≤ L - γ * potential c x)
    (hsol : ∀ x : ℝ, u (pt x (-t)) + p x * u (pt x t) - E x * u x = 0) :
    ∀ x : ℝ, u x = 0 := by
  intro x
  by_contra hx
  have hH := (abs_nonneg t).trans ht
  have h0 : (0:ℝ) ∈ uIcc (-H) H := mem_uIcc.mpr (.inl ⟨neg_nonpos.mpr hH, hH⟩)
  have hcont : Continuous (fun y : ℝ => u y) := by
    simpa only [pt_zero] using hu.line_continuous h0
  have hm := integral_pos_of_integrable_nonneg_ne_zero (x := x)
    (hcont.norm.pow 2) (hu.integrable_mass hH) (fun _ => sq_nonneg _)
    (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  have he := lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ) < 4) hm)
    (hu.four_mass_le (abs_half_le ht) hc hcd)
  have hform := hu.coercive ht hp hc hcd hγ hL hpγ hE hEγ
  simp only [hsol, mul_zero, integral_zero, Complex.zero_re] at hform
  exact not_lt_of_ge hform (mul_pos (by linarith) he)

end CriticalAMO.HalfShift
