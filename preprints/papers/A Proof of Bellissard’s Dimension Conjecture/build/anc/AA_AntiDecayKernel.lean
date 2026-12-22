module

public import AA_AntiDecayPoles
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # Removing the zeros of the antiperiodic denominator (R2–R5) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Filter HalfShift
open Complex (I)
open scoped Topology Real

variable {h τ : ℝ} {z q : ℂ} {g : ℂ → ℂ}

def scale (h : ℝ) : ℂ := π / (h : ℂ)

def divisor (h : ℝ) (z : ℂ) := Complex.sinh (scale h * z) / scale h

theorem scale_ne (hh : 0 < h) : scale h ≠ 0 := by
  exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
    (Complex.ofReal_ne_zero.mpr hh.ne')

theorem scale_step (hh : 0 < h) : scale h * pt 0 h = π * I := by
  have h₀ := Complex.ofReal_ne_zero.mpr hh.ne'
  simp [scale,pt]
  field_simp

theorem pt_neg (h : ℝ) : pt 0 (-h) = -pt 0 h := by simp [pt]

theorem divisor_analytic (h : ℝ) (z : ℂ) : AnalyticAt ℂ (divisor h) z :=
  (Complex.analyticAt_sinh.fun_comp (f := fun w => scale h * w) (by fun_prop)).div_const

theorem divisor_deriv (hh : 0 < h) (z : ℂ) :
    deriv (divisor h) z = Complex.cosh (scale h * z) := by
  have hd := (((hasDerivAt_id' z).const_mul (scale h)).csinh).div_const (scale h)
  have he : Complex.cosh (scale h * z) * (scale h * 1) / scale h =
      Complex.cosh (scale h * z) := by rw [mul_one,mul_div_cancel_right₀ _ (scale_ne hh)]
  exact hd.deriv.trans he

@[simp] theorem divisor_zero (h : ℝ) : divisor h 0 = 0 := by simp [divisor]

theorem divisor_add (hh : 0 < h) (z : ℂ) :
    divisor h (z + pt 0 h) = -divisor h z := by
  rw [divisor,mul_add,scale_step hh,Complex.sinh_add_pi_mul_I,neg_div,divisor]

theorem divisor_sub (hh : 0 < h) (z : ℂ) :
    divisor h (z + pt 0 (-h)) = -divisor h z := by
  rw [pt_neg,← sub_eq_add_neg,divisor,mul_sub,scale_step hh,
    Complex.sinh_sub_pi_mul_I,neg_div,divisor]

theorem divisor_lattice (hh : 0 < h) (hz : divisor h z = 0) :
    ∃ n : ℤ, z = pt 0 (n*h) := by
  have he : Complex.exp (scale h * z) = Complex.exp (-(scale h * z)) := by
    simpa [divisor,Complex.sinh,div_eq_zero_iff,scale_ne hh,sub_eq_zero] using hz
  obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  refine ⟨n,?_⟩
  have hp : pt 0 ((n : ℝ)*h) = n * pt 0 h := by simp [pt,mul_assoc]
  apply mul_left_cancel₀ (scale_ne hh)
  rw [hp,mul_left_comm,scale_step hh]
  linear_combination hn/2

theorem Side.q_ne (ht : Side h τ) (hh : 0 < h) : pt 0 (2*τ) ≠ 0 := by
  intro hz
  have hx := congrArg Complex.im hz
  rw [pt_im,Complex.zero_im] at hx
  rcases ht with rfl|rfl <;> linarith

theorem Side.at_q (ht : Side h τ) (hh : 0 < h) :
    divisor h (pt 0 (2*τ)) = 0 ∧ deriv (divisor h) (pt 0 (2*τ)) = -1 := by
  rw [divisor_deriv hh]
  rcases ht with rfl|rfl
  · rw [show 2*-(h/2) = -h by ring,pt_neg, mul_neg,scale_step hh,Complex.cosh_neg]
    simp [divisor,mul_neg,scale_step hh,Complex.cosh_mul_I,Complex.sinh_mul_I]
  · rw [show 2*(h/2) = h by ring,scale_step hh]
    simp [divisor,scale_step hh,Complex.cosh_mul_I,Complex.sinh_mul_I]

theorem Side.zeros (ht : Side h τ) (hh : 0 < h) (hs : |z.im-τ| ≤ h)
    (hz : divisor h z = 0) : z = 0 ∨ z = pt 0 (2*τ) := by
  obtain ⟨n,rfl⟩ := divisor_lattice hh hz
  rw [pt_im,abs_le] at hs
  rcases ht with rfl|rfl
  · have ha : (-2 : ℝ) < n := (mul_lt_mul_iff_left₀ hh).mp (by linarith)
    have hb : (n : ℝ) < 1 := (mul_lt_mul_iff_left₀ hh).mp (by linarith)
    have ha' : (-2 : ℤ) < n := by exact_mod_cast ha
    have hb' : n < 1 := by exact_mod_cast hb
    rcases (show n = 0 ∨ n = -1 by omega) with rfl|rfl
    · simp
    · right; congr 1; push_cast; ring
  · have ha : (-1 : ℝ) < n := (mul_lt_mul_iff_left₀ hh).mp (by linarith)
    have hb : (n : ℝ) < 2 := (mul_lt_mul_iff_left₀ hh).mp (by linarith)
    have ha' : (-1 : ℤ) < n := by exact_mod_cast ha
    have hb' : n < 2 := by exact_mod_cast hb
    rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl
    · simp
    · right; congr 1; push_cast; ring

/-- At a common simple zero, use the derivative quotient. The extension
is analytic, since locally it is a quotient of divided differences. -/
def removed (g φ : ℂ → ℂ) (z : ℂ) :=
  if φ z = 0 then deriv g z / deriv φ z else g z / φ z

theorem removed_analytic {φ : ℂ → ℂ} (hg : AnalyticAt ℂ g z) (hp : AnalyticAt ℂ φ z)
    (hz : φ z = 0 → g z = 0 ∧ deriv φ z ≠ 0) : AnalyticAt ℂ (removed g φ) z := by
  by_cases ha : φ z = 0
  · obtain ⟨hb,hd⟩ := hz ha
    have hl : dslope φ z z ≠ 0 := by rwa [dslope_same]
    apply ((hg.dslope z).div (hp.dslope z) hl).congr
    filter_upwards [(hp.dslope z).continuousAt.eventually_ne hl] with w hw
    by_cases he : w = z
    · simp [removed,he,dslope_same,ha]
    have h₁ : φ w ≠ 0 := by
      intro hn
      exact hw (by simp [dslope_of_ne _ he,slope_def_field,ha,hn])
    simp only [Pi.div_apply,removed,ite_eq_right h₁,dslope_of_ne _ he,slope_def_field,hb,ha,sub_zero]
    field_simp
  apply (hg.div hp ha).congr
  filter_upwards [hp.continuousAt.eventually_ne ha] with w hw
  simp [removed,hw]

def numerator (h : ℝ) (g : ℂ → ℂ) (q a b z : ℂ) :=
  g z - dslope (divisor h) 0 z * Complex.exp (-(z/h)^2) * a -
    dslope (divisor h) q z * Complex.exp (-((z-q)/h)^2) * b

def regular (h : ℝ) (g : ℂ → ℂ) (q a b : ℂ) :=
  removed (numerator h g q a b) (divisor h)

theorem numerator_analytic (h : ℝ) (hg : AnalyticAt ℂ g z) (q a b : ℂ) :
    AnalyticAt ℂ (numerator h g q a b) z := by
  have h₁ := (divisor_analytic h z).dslope 0
  have h₂ := (divisor_analytic h z).dslope q
  unfold numerator
  fun_prop

theorem regular_analytic {a b : ℂ} (ht : Side h τ) (hh : 0 < h)
    (hg : AnalyticAt ℂ g z) (h₀ : g 0 = a) (hq : g (pt 0 (2*τ)) = -b)
    (hz : |z.im-τ| ≤ h) : AnalyticAt ℂ (regular h g (pt 0 (2*τ)) a b) z := by
  obtain ⟨h₁,h₂⟩ := ht.at_q hh
  have hn := ht.q_ne hh
  apply removed_analytic (numerator_analytic h hg _ _ _) (divisor_analytic _ _)
  intro hp
  rcases ht.zeros hh hz hp with rfl|rfl
  · simp [numerator,h₀,dslope_same,dslope_of_ne _ hn.symm,slope_def_field,h₁,
      divisor_deriv hh]
  · simp [numerator,hq,dslope_same,dslope_of_ne _ hn,slope_def_field,h₁,h₂]

theorem regular_eq (a b : ℂ) (hq : divisor h q = 0) (hz : divisor h z ≠ 0) :
    regular h g q a b z = g z / divisor h z - (pole h z * a + pole h (z-q) * b) := by
  have hn : z ≠ 0 := by intro h; exact hz (by rw [h,divisor_zero])
  have hn' : z ≠ q := by intro h; exact hz (by rw [h,hq])
  simp only [regular,removed,ite_eq_right hz,numerator,dslope_of_ne _ hn,dslope_of_ne _ hn',
    slope_def_field,hq,divisor_zero,sub_zero,pole]
  field_simp
  ring

theorem Side.center_ne (ht : Side h τ) (hh : 0 < h) (hz : |z.im-τ| ≤ h/4) :
    divisor h z ≠ 0 := by
  intro hp
  have h₀ : |z.im-τ| ≤ h := by linarith
  rw [abs_le] at hz
  rcases ht.zeros hh h₀ hp with rfl|rfl
  · rw [Complex.zero_im] at hz
    rcases ht with rfl|rfl <;> linarith
  · rw [pt_im] at hz
    rcases ht with rfl|rfl <;> linarith

theorem Side.line_ne (ht : Side h τ) (hh : 0 < h) (x : ℝ) :
    divisor h (x + pt 0 τ) ≠ 0 :=
  ht.center_ne hh (by simp; positivity)

theorem divisor_ne_real (hh : 0 < h) (hz : z.re ≠ 0) : divisor h z ≠ 0 := by
  intro he
  obtain ⟨n,rfl⟩ := divisor_lattice hh he
  exact hz (pt_re 0 _)

end CriticalAMO.AntiDecay
