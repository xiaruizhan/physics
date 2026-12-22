module

public import AA_HalfShift
public import AA_Tangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith

/-! # Coercivity on the Harper half-plane

This is the negative-ray argument in ReviewHalfPlane §1. The coefficient
E is the first diagonal entry of **minus** the input transfer matrix.
The scalar difference operator subtracts E, so its energy term is +ζ.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.HalfShift.Harper
open Complex (I)
open MeasureTheory Tangent
open scoped Real ComplexConjugate

def ray (h : ℝ) (y : ℂ) : ℂ :=
  Complex.exp (2 * π * I * ((1 + (h : ℂ))/2 + I * y))

def phase (h : ℝ) (y : ℂ) : ℂ := π * I * h - 2 * π * y

def diagonal (h : ℝ) (ζ y : ℂ) : ℂ := -(ζ - ray h y - (ray h y)⁻¹)

/-- Direct link to the Laurent transfer matrix at s = 1 and k = 0. -/
theorem transfer_neg (h : ℝ) (ζ y : ℂ) :
    -(c0 ζ 1 0 - ray h y • p0 0 - (ray h y)⁻¹ • q0 0) =
      !![diagonal h ζ y, -1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c0, p0, q0, diagonal]

theorem ray_eq (h : ℝ) (y : ℂ) :
    ray h y = -Complex.exp (phase h y) := by
  have hs : 2 * π * I * ((1 + (h : ℂ))/2 + I * y) = π * I + phase h y := by
    unfold phase
    linear_combination (2 * (π:ℂ) * y) * Complex.I_sq
  rw [ray, hs, Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]

theorem diagonal_eq (h : ℝ) (ζ y : ℂ) :
    diagonal h ζ y = -(ζ + Complex.exp (phase h y) + Complex.exp (-phase h y)) := by
  rw [diagonal, ray_eq, inv_neg, Complex.exp_neg, sub_neg_eq_add, sub_neg_eq_add]

def coeff (h τ : ℝ) (ζ z : ℂ) : ℂ := diagonal h ζ (z + pt 0 τ)

theorem coeff_eq (h τ : ℝ) (ζ : ℂ) (x : ℝ) :
    coeff h τ ζ x =
      -(ζ + Complex.exp (pt (-(2*π*x)) (π*(h-2*τ))) +
        Complex.exp (-pt (-(2*π*x)) (π*(h-2*τ)))) := by
  have hs : phase h ((x : ℂ) + pt 0 τ) = pt (-(2*π*x)) (π*(h-2*τ)) := by
    unfold phase pt
    push_cast
    ring
  rw [coeff, diagonal_eq, hs]

theorem coeff_re (h τ : ℝ) (ζ : ℂ) (x : ℝ) :
    (coeff h τ ζ x).re =
      -ζ.re - Real.cos (π*(h-2*τ)) * potential (2*π) x := by
  rw [coeff_eq]
  simp only [Complex.neg_re, Complex.add_re, Complex.exp_re, Complex.neg_im,
    pt_re, pt_im, neg_neg, Real.cos_neg, potential]
  ring

theorem coeff_norm (h τ : ℝ) (ζ : ℂ) (x : ℝ) :
    ‖coeff h τ ζ x‖ ≤ ‖ζ‖ + potential (2*π) x := by
  rw [coeff_eq, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
  simp only [Complex.norm_exp, Complex.neg_re, pt_re, neg_neg, potential]
  ring

theorem differentiable_coeff (h τ : ℝ) (ζ : ℂ) :
    Differentiable ℂ (coeff h τ ζ) := by
  intro z
  change DifferentiableAt ℂ (fun z => diagonal h ζ (z + pt 0 τ)) z
  simp only [diagonal_eq, phase]
  fun_prop

theorem differentiable_energy (h τ : ℝ) (z : ℂ) :
    Differentiable ℂ (fun ζ => coeff h τ ζ z) := by
  unfold coeff diagonal
  fun_prop

variable {h τ C d : ℝ} {ζ : ℂ} {u : ℂ → ℂ}

theorem phase_bounds (hτ : |τ| ≤ h/2) :
    0 ≤ π*(h-2*τ) ∧ π*(h-2*τ) ≤ 2*π*h := by
  rw [abs_le] at hτ
  constructor
  · exact mul_nonneg Real.pi_pos.le (by linarith)
  · have hi := mul_le_mul_of_nonneg_left (show h-2*τ ≤ 2*h by linarith) Real.pi_pos.le
    exact hi.trans_eq (by ring)

theorem cos_lower (hh : h ≤ 1/6) (hτ : |τ| ≤ h/2) :
    1/2 ≤ Real.cos (π*(h-2*τ)) := by
  obtain ⟨hl, hu⟩ := phase_bounds hτ
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi hl (by linarith [Real.pi_pos])
  exact hu.trans ((mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*π by positivity)).trans_eq
    (by ring))

theorem coeff_re_bound (hh : h ≤ 1/6) (hτ : |τ| ≤ h/2) (hζ : -1 < ζ.re) (x : ℝ) :
    (coeff h τ ζ x).re ≤ 1 - (1/2) * potential (2*π) x := by
  rw [coeff_re]
  exact sub_le_sub (by linarith) (mul_le_mul_of_nonneg_right (cos_lower hh hτ)
    ((show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower _ _)))

theorem coeff_integrable (hu : OnStrip u (-h) h C d) (hh : 0 ≤ h) (hd : π < d)
    (τ : ℝ) (ζ : ℂ) :
    Integrable (fun x : ℝ => coeff h τ ζ x * (↑(‖u x‖ ^ 2) : ℂ)) := by
  apply hu.integrable_diagonal hh (c := 2*π) (B := ‖ζ‖ + 1) (by positivity)
    (by linarith) ((differentiable_coeff h τ ζ).continuous.comp Complex.continuous_ofReal)
  intro x
  refine (coeff_norm h τ ζ x).trans ?_
  rw [add_mul, one_mul]
  exact add_le_add_left (le_mul_of_one_le_right (norm_nonneg _)
    ((show (1:ℝ) ≤ 2 by norm_num).trans (potential_lower _ _))) _

def difference (h τ : ℝ) (ζ : ℂ) (u : ℂ → ℂ) (x : ℝ) :=
  u (pt x (-h)) + u (pt x h) - coeff h τ ζ x * u x

/-- Half-plane coercivity, uniform for all three relevant centers and
indeed the entire interval -h/2 ≤ τ ≤ h/2. -/
theorem coercive (hu : OnStrip u (-h) h C d) (hd : π < d)
    (hh : h ≤ 1/6) (hτ : |τ| ≤ h/2) (hζ : -1 < ζ.re) :
    (1/4) * energy u (h/2) (2*π) ≤
      (∫ x : ℝ, conj (u x) * difference h τ ζ u x).re := by
  have h0 : 0 ≤ h := by linarith [abs_nonneg τ]
  have hi := coeff_integrable hu h0 hd τ ζ
  have hm := hu.coercive (t := h) (le_of_eq (abs_of_nonneg h0)) (weight_one _)
    (c := 2*π) (γ := 1/2) (L := 1) (by positivity) (by linarith) (by norm_num)
    (by norm_num) (fun _ => by norm_num) hi (coeff_re_bound hh hτ hζ)
  simpa only [show (1:ℝ)/2 - 1/4 = 1/4 by norm_num, one_mul, difference] using hm

theorem kernel_eq_zero (hu : OnStrip u (-h) h C d) (hd : π < d)
    (hh : h ≤ 1/6) (hτ : |τ| ≤ h/2) (hζ : -1 < ζ.re)
    (hsol : ∀ x : ℝ, difference h τ ζ u x = 0) : ∀ x : ℝ, u x = 0 := by
  have h0 : 0 ≤ h := by linarith [abs_nonneg τ]
  exact hu.kernel_eq_zero (t := h) (le_of_eq (abs_of_nonneg h0)) (weight_one _)
    (c := 2*π) (γ := 1/2) (L := 1) (by positivity) (by linarith) (by norm_num)
    (by norm_num) (by norm_num) (fun _ => by norm_num) (coeff_integrable hu h0 hd τ ζ)
    (coeff_re_bound hh hτ hζ) (by simpa only [one_mul, difference] using hsol)

end CriticalAMO.HalfShift.Harper

namespace CriticalAMO.HalfShift.Chart
open MeasureTheory Tangent
open Complex (I)
open scoped Real ComplexConjugate

variable {h τ C d ε δ : ℝ} {ζ : ℂ} {u p E : ℂ → ℂ}

/-- The errors allowed in (V2) after shifting to the line τ.  It suffices
to bound E relative to the unperturbed exponential potential. -/
structure Approx (h τ : ℝ) (ζ : ℂ) (p E : ℂ → ℂ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  line : |τ| ≤ h/2
  holo : ∀ z : ℂ, z.im ∈ Set.uIcc 0 (-(h/2)) → DifferentiableAt ℂ p z
  near_one : ∀ z : ℂ, z.im ∈ Set.uIcc 0 (-(h/2)) → ‖p z - 1‖ ≤ ε
  cont : Continuous (fun x : ℝ => E x)
  error : ∀ x : ℝ, ‖E x - Harper.coeff h τ ζ x‖ ≤ ε * potential (2*π) x

theorem Approx.h_nonneg (w : Approx h τ ζ p E ε) : 0 ≤ h := by
  linarith [w.line, abs_nonneg τ]

theorem Approx.weight (w : Approx h τ ζ p E ε) :
    Weight p (-(h/2)) (ε+1) := by
  refine ⟨w.holo, fun z hz => ?_⟩
  have hm := norm_add_le (p z - 1) 1
  rw [sub_add_cancel, norm_one] at hm
  exact hm.trans (add_le_add_left (w.near_one z hz) _)

theorem Approx.integrable (w : Approx h τ ζ p E ε)
    (hu : OnStrip u (-h) h C d) (hd : π < d) :
    Integrable (fun x : ℝ => E x * (↑(‖u x‖ ^ 2) : ℂ)) := by
  apply hu.integrable_diagonal w.h_nonneg (c := 2*π) (B := ε + ‖ζ‖ + 1)
    (by positivity) (by linarith) w.cont
  intro x
  have ht := (norm_add_le (E x - Harper.coeff h τ ζ x) _).trans
    (add_le_add (w.error x) (Harper.coeff_norm h τ ζ x))
  rw [sub_add_cancel] at ht
  refine ht.trans ?_
  have hz := le_mul_of_one_le_right (norm_nonneg ζ)
    ((show (1:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x))
  linarith

theorem Approx.p_re (w : Approx h τ ζ p E ε) (hsmall : ε + 2*π*h ≤ δ/8)
    (x : ℝ) : 1 - δ/8 ≤ (p (pt x (-(h/2)))).re := by
  have he := w.near_one (pt x (-(h/2))) (by simp)
  have hl := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).1
  rw [Complex.sub_re, Complex.one_re] at hl
  linarith [mul_nonneg (show 0 ≤ 2*π by positivity) w.h_nonneg]

theorem Approx.E_re (w : Approx h τ ζ p E ε) (hsmall : ε + 2*π*h ≤ δ/8)
    (hζ : -4 + δ ≤ ζ.re) (x : ℝ) :
    (E x).re ≤ 4 - δ - (1-δ/8) * potential (2*π) x := by
  have hc := Real.abs_cos_sub_cos_le 0 (π*(h-2*τ))
  rw [Real.cos_zero, zero_sub, abs_neg, abs_of_nonneg (Harper.phase_bounds w.line).1] at hc
  have hcos : 1 - δ/8 ≤ Real.cos (π*(h-2*τ)) - ε := by
    linarith [(abs_le.mp hc).2, (Harper.phase_bounds w.line).2]
  have he := (Complex.re_le_norm _).trans (w.error x)
  rw [Complex.sub_re, Harper.coeff_re] at he
  have hv := (show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x)
  linarith only [he, mul_le_mul_of_nonneg_right hcos hv, hζ]

def difference (h : ℝ) (p E u : ℂ → ℂ) (x : ℝ) :=
  u (pt x (-h)) + p x * u (pt x h) - E x * u x

theorem Approx.coercive (w : Approx h τ ζ p E ε)
    (hu : OnStrip u (-h) h C d) (hd : π < d)
    (hδ : 0 < δ) (hδ' : δ ≤ 4) (hζ : -4 + δ ≤ ζ.re)
    (hsmall : ε + 2*π*h ≤ δ/8) :
    (δ/8) * energy u (h/2) (2*π) ≤
      (∫ x : ℝ, conj (u x) * difference h p E u x).re := by
  have hh := le_of_eq (abs_of_nonneg w.h_nonneg)
  have hi := hu.coercive hh w.weight (c := 2*π) (by positivity) (by linarith)
    (γ := 1-δ/8) (L := 4-δ) (by linarith) (by linarith)
    (w.p_re hsmall) (w.integrable hu hd) (w.E_re hsmall hζ)
  rw [show 1-δ/8-(4-δ)/4 = δ/8 by ring] at hi
  exact hi

theorem Approx.kernel_eq_zero (w : Approx h τ ζ p E ε)
    (hu : OnStrip u (-h) h C d) (hd : π < d)
    (hδ : 0 < δ) (hδ' : δ ≤ 4) (hζ : -4 + δ ≤ ζ.re)
    (hsmall : ε + 2*π*h ≤ δ/8)
    (hsol : ∀ x : ℝ, difference h p E u x = 0) :
    ∀ x : ℝ, u x = 0 := by
  have hh := le_of_eq (abs_of_nonneg w.h_nonneg)
  exact hu.kernel_eq_zero hh w.weight (c := 2*π) (by positivity) (by linarith)
    (γ := 1-δ/8) (L := 4-δ) (by linarith) (by linarith) (by linarith)
    (w.p_re hsmall) (w.integrable hu hd) (w.E_re hsmall hζ) hsol

/-! ## Producing the errors from a triangular companion chart -/

structure Laurent where
  c : ℂ
  a : ℂ
  b : ℂ

def Laurent.size (L : Laurent) := ‖L.c‖ + ‖L.a‖ + ‖L.b‖

theorem Laurent.size_nonneg (L : Laurent) : 0 ≤ L.size := by
  unfold Laurent.size
  positivity

def Laurent.val (L : Laurent) (h : ℝ) (y : ℂ) :=
  L.c + L.a * Harper.ray h y + L.b * (Harper.ray h y)⁻¹

def B (ζ s t l : ℂ) : Laurent :=
  ⟨l*ζ - 2*l*s*t - s - l^2*s, -l-l^2*t, -t-l⟩

def D (s t l : ℂ) : Laurent := ⟨-s*t-l*s, -l*t, 0⟩

/-- B and D are the entries of the negative-ray matrix conjugated by
the shear with upper-right entry l. In particular A+D is independent of l. -/
theorem shear (h : ℝ) (ζ s t l y : ℂ) :
    !![1,l;0,1] *
        (-(c0 ζ s t - Harper.ray h y • p0 t - (Harper.ray h y)⁻¹ • q0 t)) *
        !![1,-l;0,1] =
      !![Harper.diagonal h ζ y - (D s t l).val h y, (B ζ s t l).val h y;
         s + t * Harper.ray h y, (D s t l).val h y] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, c0, p0, q0, Laurent.val, D, B,
      Harper.diagonal] <;> ring

theorem Laurent.differentiable (L : Laurent) (h : ℝ) :
    Differentiable ℂ (L.val h) := by
  unfold val
  simp only [Harper.ray_eq, inv_neg, ← Complex.exp_neg, Harper.phase]
  fun_prop

theorem ray_norm (h : ℝ) (z : ℂ) :
    ‖Harper.ray h z‖ + ‖(Harper.ray h z)⁻¹‖ = potential (2*π) z.re := by
  rw [Harper.ray_eq, inv_neg, ← Complex.exp_neg, norm_neg, norm_neg,
    Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
  have hr : (Harper.phase h z).re = -(2*π*z.re) := by
    simp [Harper.phase]
  rw [hr, neg_neg, add_comm, potential]

theorem Laurent.norm_val_le (L : Laurent) (h : ℝ) (z : ℂ) :
    ‖L.val h z‖ ≤ L.size * potential (2*π) z.re := by
  unfold val size
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_mul, norm_mul, add_mul, add_mul]
  have hv := (show (1:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) z.re)
  refine add_le_add (add_le_add (le_mul_of_one_le_right (norm_nonneg _) hv) ?_) ?_
  · rw [← ray_norm h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  · rw [← ray_norm h]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)

theorem ray_translate (h : ℝ) (z : ℂ) (v : ℝ) :
    Harper.ray h (z + pt 0 v) = Harper.ray h z * Complex.exp (I * (↑(-(2*π*v)) : ℂ)) := by
  have hs : Harper.phase h (z + pt 0 v) =
      Harper.phase h z + I * (↑(-(2*π*v)) : ℂ) := by
    unfold Harper.phase pt
    push_cast
    ring
  rw [Harper.ray_eq, Harper.ray_eq, hs, Complex.exp_add, neg_mul]

theorem Laurent.norm_translate_le (L : Laurent) (h : ℝ) (z : ℂ) (v : ℝ) :
    ‖L.val h (z + pt 0 v) - L.val h z‖ ≤
      L.size * (2*π*|v|) * potential (2*π) z.re := by
  let x := Harper.ray h z
  let r := 2*π*v
  let e := fun t : ℝ => Complex.exp (I * t)
  have hsub : L.val h (z + pt 0 v) - L.val h z =
      L.a*x*(e (-r)-1) + L.b*x⁻¹*(e r-1) := by
    simp only [Laurent.val, ray_translate, mul_inv, ← Complex.exp_neg,
      Complex.ofReal_neg, mul_neg, neg_neg, r, e, x]
    ring
  have hm : ‖r‖ = 2*π*|v| := by
    rw [Real.norm_eq_abs, show r = 2*π*v by rfl, abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
  have hb (t : ℝ) : ‖e t - 1‖ ≤ ‖t‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  have hl := hb (-r)
  rw [norm_neg, hm] at hl
  have hr := (hb r).trans_eq hm
  rw [hsub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul (L.b*x⁻¹), norm_mul L.b]
  have ha : ‖L.a‖ ≤ L.size := by unfold size; linarith [norm_nonneg L.c, norm_nonneg L.b]
  have hb' : ‖L.b‖ ≤ L.size := by unfold size; linarith [norm_nonneg L.c, norm_nonneg L.a]
  rw [← ray_norm h, mul_add]
  refine add_le_add ?_ ?_
  · rw [mul_right_comm L.size]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ha (norm_nonneg _)) hl
      (norm_nonneg _) (mul_nonneg L.size_nonneg (norm_nonneg _))
  · rw [mul_right_comm L.size]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)) hr
      (norm_nonneg _) (mul_nonneg L.size_nonneg (norm_nonneg _))

theorem Laurent.val_eq_zero_freq (L : Laurent) (h : ℝ) (z : ℂ) :
    L.val h z = L.val 0 ((z.re : ℂ) + pt 0 (z.im - h/2)) := by
  have hs : Harper.phase h z = Harper.phase 0 ((z.re : ℂ) + pt 0 (z.im-h/2)) := by
    unfold Harper.phase pt
    push_cast
    conv_lhs => rw [← Complex.re_add_im z]
    ring
  simp only [val, Harper.ray_eq, hs]

def prev (τ h : ℝ) (z : ℂ) := z + pt 0 τ + pt 0 h

@[simp] theorem prev_re (τ h : ℝ) (z : ℂ) : (prev τ h z).re = z.re := by simp [prev]

def ratio (U : Laurent) (h τ : ℝ) (z : ℂ) :=
  U.val h (z + pt 0 τ) / U.val h (prev τ h z)

def companion (U V : Laurent) (h τ : ℝ) (ζ z : ℂ) :=
  Harper.coeff h τ ζ z - V.val h (z + pt 0 τ) + ratio U h τ z * V.val h (prev τ h z)

/-- Only the frozen negative **real** ray is tested.  The loss of a
factor of two allows for the small angular shift on the actual strip. -/
structure Separated (U : Laurent) (m : ℝ) : Prop where
  pos : 0 < m
  lower : ∀ x : ℝ, 2*m * potential (2*π) x ≤ ‖U.val 0 x‖

variable {U V : Laurent} {m : ℝ}

theorem Separated.denom (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m)
    {z : ℂ} (hz : z.im ∈ Set.uIcc 0 (-(h/2))) :
    m * potential (2*π) z.re ≤ ‖U.val h (prev τ h z)‖ := by
  have hh : 0 ≤ h := by linarith [abs_nonneg τ]
  rw [Set.uIcc_of_ge (by linarith : -(h/2) ≤ 0), Set.mem_Icc] at hz
  rw [abs_le] at hτ
  have hv : |(prev τ h z).im - h/2| ≤ h := by
    simp only [prev, Complex.add_im, pt_im]
    rw [abs_le]
    constructor <;> linarith
  have hdiff := U.norm_translate_le 0 z.re ((prev τ h z).im - h/2)
  rw [Complex.ofReal_re] at hdiff
  have hle := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv (show (0:ℝ) ≤ 2*π by positivity)) U.size_nonneg).trans hsmall
  have hd := hdiff.trans (mul_le_mul_of_nonneg_right hle
    ((show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower _ _)))
  rw [norm_sub_rev] at hd
  have ht := (norm_sub_norm_le _ _).trans hd
  rw [U.val_eq_zero_freq h, prev_re]
  linarith only [ht, hs.lower z.re]

theorem Separated.denom_ne (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m)
    {z : ℂ} (hz : z.im ∈ Set.uIcc 0 (-(h/2))) :
    U.val h (prev τ h z) ≠ 0 := by
  exact norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hs.pos
    ((show (0:ℝ) < 2 by norm_num).trans_le (potential_lower _ _))) (hs.denom hτ hsmall hz))

theorem Separated.ratio_diff (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m)
    {z : ℂ} (hz : z.im ∈ Set.uIcc 0 (-(h/2))) :
    DifferentiableAt ℂ (ratio U h τ) z := by
  unfold ratio
  exact ((U.differentiable h).differentiableAt.comp z
    (f := fun z => z + pt 0 τ) (differentiableAt_id.add_const _)).div
      ((U.differentiable h).differentiableAt.comp z (f := prev τ h) (by unfold prev; fun_prop))
      (hs.denom_ne hτ hsmall hz)

def ratioCost (U : Laurent) (m h : ℝ) := U.size * (2*π*h) / m

theorem Separated.ratioCost_nonneg (hs : Separated U m) (hh : 0 ≤ h) :
    0 ≤ ratioCost U m h :=
  div_nonneg (mul_nonneg U.size_nonneg (by positivity)) hs.pos.le

theorem Separated.ratio_bound (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m)
    {z : ℂ} (hz : z.im ∈ Set.uIcc 0 (-(h/2))) :
    ‖ratio U h τ z - 1‖ ≤ ratioCost U m h := by
  have hh : 0 ≤ h := by linarith [abs_nonneg τ]
  have hden := hs.denom_ne hτ hsmall hz
  rw [ratio, div_sub_one hden, norm_div, div_le_iff₀ (norm_pos_iff.mpr hden), norm_sub_rev]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs.denom hτ hsmall hz)
    (hs.ratioCost_nonneg hh))
  rw [← mul_assoc, ratioCost, div_mul_cancel₀ _ hs.pos.ne']
  simpa only [prev, Complex.add_re, pt_re, add_zero, abs_of_nonneg hh] using
    U.norm_translate_le h (z + pt 0 τ) h

def cost (U V : Laurent) (m h : ℝ) :=
  ratioCost U m h + (ratioCost U m h + 2*π*h) * V.size

theorem Separated.ratioCost_le_cost (hs : Separated U m) (hh : 0 ≤ h) :
    ratioCost U m h ≤ cost U V m h :=
  le_add_of_nonneg_right (mul_nonneg (add_nonneg (hs.ratioCost_nonneg hh)
    (by positivity)) V.size_nonneg)

theorem Separated.companion_bound (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m) (V : Laurent) (ζ : ℂ) (x : ℝ) :
    ‖companion U V h τ ζ x - Harper.coeff h τ ζ x‖ ≤
      cost U V m h * potential (2*π) x := by
  have hh : 0 ≤ h := by linarith [abs_nonneg τ]
  have hp := hs.ratio_bound hτ hsmall (z := x) (by simp)
  have hp0 := hs.ratioCost_nonneg hh
  have hd := V.norm_val_le h (prev τ h x)
  simp only [prev_re, Complex.ofReal_re] at hd
  have hv := V.norm_translate_le h ((x:ℂ) + pt 0 τ) h
  simp only [Complex.add_re, pt_re, add_zero, Complex.ofReal_re, abs_of_nonneg hh] at hv
  have he : companion U V h τ ζ x - Harper.coeff h τ ζ x =
      (ratio U h τ x - 1) * V.val h (prev τ h x) +
        (V.val h (prev τ h x) - V.val h ((x:ℂ) + pt 0 τ)) := by
    unfold companion
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul hp hd (norm_nonneg _) hp0) hv).trans ?_
  have hpos := mul_nonneg hp0
    ((show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x))
  unfold cost
  linarith only [hpos]

/-- A separated upper-right entry gives (V2) with relative potential
error, without requiring cancellation in the tails of D/B. -/
theorem Separated.approx (hs : Separated U m) (hτ : |τ| ≤ h/2)
    (hsmall : U.size * (2*π*h) ≤ m) (V : Laurent) (ζ : ℂ) :
    Approx h τ ζ (ratio U h τ) (companion U V h τ ζ) (cost U V m h) := by
  have hh : 0 ≤ h := by linarith [abs_nonneg τ]
  have hbound := hs.ratioCost_le_cost (V := V) hh
  refine ⟨(hs.ratioCost_nonneg hh).trans hbound, hτ, fun _ hz => hs.ratio_diff hτ hsmall hz,
    fun _ hz => (hs.ratio_bound hτ hsmall hz).trans hbound, ?_,
    hs.companion_bound hτ hsmall V ζ⟩
  rw [continuous_iff_continuousAt]
  intro x
  have hratio := (hs.ratio_diff hτ hsmall (z := x) (by simp)).continuousAt
    |>.comp (f := Complex.ofReal) Complex.continuous_ofReal.continuousAt
  have he := (Harper.differentiable_coeff h τ ζ).continuous.comp Complex.continuous_ofReal
  have hd : Continuous (fun x : ℝ => V.val h ((x : ℂ) + pt 0 τ)) :=
    (V.differentiable h).continuous.comp (Complex.continuous_ofReal.add continuous_const)
  have hd' : Continuous (fun x : ℝ => V.val h (prev τ h x)) :=
    (V.differentiable h).continuous.comp
      ((Complex.continuous_ofReal.add continuous_const).add continuous_const)
  exact (he.continuousAt.sub hd.continuousAt).add (hratio.mul hd'.continuousAt)

theorem cost_eq (U V : Laurent) (m h : ℝ) :
    cost U V m h + 2*π*h =
      (1+U.size/m) * (1+V.size) * (2*π*h) := by
  unfold cost ratioCost
  ring

/-- A single smallness condition works over any collection of charts
with the same frozen separation m and common coefficient bound M. -/
theorem Separated.window (hs : Separated U m) {M : ℝ}
    (hU : U.size ≤ M) (hV : V.size ≤ M) (hτ : |τ| ≤ h/2)
    (hδ : δ ≤ 4) (hsmall : (1+M/m) * (1+M) * (2*π*h) ≤ δ/8)
    (ζ : ℂ) :
    Approx h τ ζ (ratio U h τ) (companion U V h τ ζ) (cost U V m h) ∧
      cost U V m h + 2*π*h ≤ δ/8 := by
  have hh : 0 ≤ h := by linarith [abs_nonneg τ]
  have hπ : 0 ≤ 2*π*h := by positivity
  have hM := U.size_nonneg.trans hU
  have h1 : 0 ≤ 1 + M/m := add_nonneg zero_le_one (div_nonneg hM hs.pos.le)
  have hc : cost U V m h + 2*π*h ≤ δ/8 := by
    rw [cost_eq]
    refine le_trans ?_ hsmall
    exact mul_le_mul_of_nonneg_right (mul_le_mul
      (add_le_add_right (div_le_div_of_nonneg_right hU hs.pos.le) _)
      (add_le_add_right hV _) (add_nonneg zero_le_one V.size_nonneg) h1) hπ
  have hr : ratioCost U m h ≤ 1 := by
    linarith [hs.ratioCost_le_cost (V := V) hh]
  rw [ratioCost, div_le_iff₀ hs.pos, one_mul] at hr
  exact ⟨hs.approx hτ hr V ζ, hc⟩

/-! ## Compactifying the frozen negative ray -/

def compactPoly (U : Laurent) (q : ℝ) : ℂ :=
  U.c*q*(1-q) - U.a*q^2 - U.b*(1-q)^2

theorem compactPoly_eq (U : Laurent) (x : ℝ) :
    let X := Real.exp (-(2*π*x))
    compactPoly U (X/(1+X)) = Complex.ofReal (X/(1+X)^2) * U.val 0 x := by
  dsimp only
  have hξ : Harper.ray 0 x = -(↑(Real.exp (-(2*π*x))) : ℂ) := by
    rw [Harper.ray_eq, Complex.ofReal_exp]
    unfold Harper.phase
    push_cast
    ring_nf
  rw [Laurent.val, hξ]
  let X := Real.exp (-(2*π*x))
  have hx : 0 < X := Real.exp_pos _
  have hX : (X:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : 1 + (X:ℂ) ≠ 0 := by exact_mod_cast (show 0 < 1+X by positivity).ne'
  unfold compactPoly
  simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_add,
    Complex.ofReal_one]
  change U.c * ((X:ℂ)/(1+X)) * (1-((X:ℂ)/(1+X))) -
      U.a * ((X:ℂ)/(1+X))^2 - U.b * (1-((X:ℂ)/(1+X)))^2 =
    ((X:ℂ)/(1+X)^2) * (U.c + U.a * (-(X:ℂ)) + U.b * (-(X:ℂ))⁻¹)
  rw [inv_neg]
  field_simp
  ring

theorem compactPoly_ne (ha : U.a ≠ 0) (hb : U.b ≠ 0)
    (hu : ∀ x : ℝ, U.val 0 x ≠ 0) {q : ℝ} (hq : q ∈ Set.Icc (0:ℝ) 1) :
    compactPoly U q ≠ 0 := by
  rcases eq_or_lt_of_le hq.1 with rfl | h0
  · simpa [compactPoly] using hb
  rcases eq_or_lt_of_le hq.2 with rfl | h1
  · simpa [compactPoly] using ha
  have hq' : 0 < 1-q := by linarith
  let x := -Real.log (q/(1-q)) / (2*π)
  have hx : Real.exp (-(2*π*x)) = q/(1-q) := by
    unfold x
    rw [mul_div_cancel₀ _ (show 2*π ≠ 0 by positivity), neg_neg, Real.exp_log (by positivity)]
  have he : Real.exp (-(2*π*x))/(1 + Real.exp (-(2*π*x))) = q := by
    rw [hx, div_eq_iff (by positivity)]
    field_simp
    ring
  have hp := compactPoly_eq U x
  dsimp only at hp
  rw [he] at hp
  rw [hp]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) (hu x)
  positivity

theorem compact_weight_le (x : ℝ) :
    let X := Real.exp (-(2*π*x))
    X/(1+X)^2 * potential (2*π) x ≤ 1 := by
  let X := Real.exp (-(2*π*x))
  have hx : 0 < X := Real.exp_pos _
  have hv : potential (2*π) x = X⁻¹+X := by
    unfold potential X
    rw [Real.exp_neg, inv_inv]
  dsimp only
  rw [hv]
  change X/(1+X)^2 * (X⁻¹+X) ≤ 1
  field_simp
  nlinarith

/-- Separation follows from avoiding the two endpoint directions and
the left eigenlines on the frozen ray. -/
theorem separated_of_ne (ha : U.a ≠ 0) (hb : U.b ≠ 0)
    (hu : ∀ x : ℝ, U.val 0 x ≠ 0) : ∃ m : ℝ, Separated U m := by
  have hc : Continuous (fun q => ‖compactPoly U q‖) := by
    unfold compactPoly
    fun_prop
  obtain ⟨q, hq, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.continuousOn
  have hp := norm_pos_iff.mpr (compactPoly_ne ha hb hu hq)
  refine ⟨‖compactPoly U q‖/2, half_pos hp, ?_⟩
  intro x
  let X := Real.exp (-(2*π*x))
  have hx : 0 < X := Real.exp_pos _
  have hm : ‖compactPoly U q‖ ≤ ‖compactPoly U (X/(1+X))‖ :=
    hmin ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  have eq := compactPoly_eq U x
  change compactPoly U (X/(1+X)) = Complex.ofReal (X/(1+X)^2) * U.val 0 x at eq
  rw [eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hm
  rw [show 2*(‖compactPoly U q‖/2) = ‖compactPoly U q‖ by ring]
  have hv := (show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x)
  refine (mul_le_mul_of_nonneg_right hm hv).trans ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_left (norm_nonneg _) (compact_weight_le x)

def delta (U V : Laurent) : Laurent := ⟨U.c-V.c,U.a-V.a,U.b-V.b⟩

theorem Separated.perturb (hs : Separated U m) (hd : (delta U V).size ≤ m) :
    Separated V (m/2) := by
  refine ⟨half_pos hs.pos, fun x => ?_⟩
  have hv := (show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x)
  have ht := (delta U V).norm_val_le 0 x
  rw [Complex.ofReal_re] at ht
  have he : (delta U V).val 0 x = U.val 0 x - V.val 0 x := by
    unfold delta Laurent.val
    ring
  rw [he] at ht
  have hb := (norm_sub_norm_le _ _).trans (ht.trans (mul_le_mul_of_nonneg_right hd hv))
  linarith only [hb, hs.lower x]

open Filter
open scoped Topology

abbrev Params := ℂ × ℂ × ℂ
def upper (l : ℂ) (w : Params) := B w.1 w.2.1 w.2.2 l
def lower (l : ℂ) (w : Params) := D w.2.1 w.2.2 l

theorem chart_neighborhood {l : ℂ} {w : Params}
    (ha : (upper l w).a ≠ 0) (hb : (upper l w).b ≠ 0)
    (hu : ∀ x : ℝ, (upper l w).val 0 x ≠ 0) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ᶠ v in 𝓝 w,
      Separated (upper l v) m ∧ (upper l v).size ≤ M ∧ (lower l v).size ≤ M := by
  obtain ⟨m, hs⟩ := separated_of_ne ha hb hu
  let M := (upper l w).size + (lower l w).size + 1
  have hc : Continuous (fun v => (delta (upper l w) (upper l v)).size) := by
    simp only [delta, upper, B, Laurent.size]
    fun_prop
  have hcU : Continuous (fun v => (upper l v).size) := by
    simp only [upper, B, Laurent.size]
    fun_prop
  have hcV : Continuous (fun v => (lower l v).size) := by
    simp only [lower, D, Laurent.size]
    fun_prop
  have hs0 : (delta (upper l w) (upper l w)).size < m := by
    simpa [delta, Laurent.size] using hs.pos
  have hU := (upper l w).size_nonneg
  have hV := (lower l w).size_nonneg
  refine ⟨m/2, M, half_pos hs.pos, by unfold M; linarith, ?_⟩
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hs0),
    hcU.continuousAt.eventually (gt_mem_nhds (show (upper l w).size < M by unfold M; linarith)),
    hcV.continuousAt.eventually (gt_mem_nhds (show (lower l w).size < M by unfold M; linarith))]
    with v hv hvU hvV
  exact ⟨hs.perturb (le_of_lt hv), le_of_lt hvU, le_of_lt hvV⟩

/-- A fixed complex neighborhood and a single threshold for all its
coefficients. No analytic dependence of a chosen frame is required. -/
theorem local_window {l : ℂ} {w : Params} (hw : -4 < w.1.re)
    (ha : (upper l w).a ≠ 0) (hb : (upper l w).b ≠ 0)
    (hu : ∀ x : ℝ, (upper l w).val 0 x ≠ 0) :
    ∃ δ h₀ : ℝ, 0 < δ ∧ δ ≤ 4 ∧ 0 < h₀ ∧ ∀ᶠ v in 𝓝 w, -4+δ ≤ v.1.re ∧
      ∀ h : ℝ, h ≤ h₀ → ∀ τ : ℝ, |τ| ≤ h/2 → ∃ ε : ℝ,
        Approx h τ v.1 (ratio (upper l v) h τ)
          (companion (upper l v) (lower l v) h τ v.1) ε ∧ ε+2*π*h ≤ δ/8 := by
  obtain ⟨m, M, hm, hM, hnb⟩ := chart_neighborhood ha hb hu
  let δ := min 1 ((4+w.1.re)/2)
  have hδ : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ' : δ ≤ 4 := (min_le_left _ _).trans (by norm_num)
  have he : -4+δ < w.1.re := by
    linarith [show δ ≤ (4+w.1.re)/2 from min_le_right _ _]
  let A := (1+M/m)*(1+M)*(2*π)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨δ, (δ/8)/A, hδ, hδ', by positivity, ?_⟩
  have hc : Continuous (fun v : Params => v.1.re) := by fun_prop
  filter_upwards [hnb, hc.continuousAt.eventually (lt_mem_nhds he)] with v hv hev
  refine ⟨le_of_lt hev, fun h hh τ hτ => ⟨_, hv.1.window hv.2.1 hv.2.2 hτ hδ' ?_ v.1⟩⟩
  rw [← mul_assoc, mul_comm _ h]
  exact (le_div_iff₀ hA).mp hh

/-! ## A concrete choice of the shear on the real parameter surface -/

def slope (k : ℝ) := if 0 ≤ k then (1:ℝ)/3 else -1/3

theorem slope_bounds {k : ℝ} (hk : |k| ≤ 1) :
    slope k ^ 2 = 1/9 ∧ 0 ≤ slope k*k ∧ slope k*k ≤ 1/3 := by
  rw [abs_le] at hk
  unfold slope
  split <;> constructor <;> norm_num
  all_goals constructor <;> linarith

private theorem stationary_sign {e k κ : ℝ} {s : ℂ} (he : -4 < e)
    (hs : ‖s‖ = 1) (hr : s.re = 0) (hκ : 0 ≤ κ*k)
    (hsurf : 2*(1+k^2)*s.im = -(k*e)) : 0 < e ∧ κ*s.im ≤ 0 := by
  have hi : |s.im| = 1 := by
    simpa [Complex.norm_def, Complex.normSq_apply, hr, ← pow_two, Real.sqrt_sq_eq_abs] using hs
  have h := congrArg abs hsurf
  have hq : 0 < 2*(1+k^2) := by positivity
  rw [abs_mul, hi, mul_one, abs_of_pos hq, abs_neg, abs_mul] at h
  have hk : 0 < |k| := by
    by_contra! h0
    have hz := le_antisymm h0 (abs_nonneg k)
    rw [hz, zero_mul] at h
    linarith
  have hpos : 0 < e := by
    by_contra! hn
    rw [abs_of_nonpos hn] at h
    nlinarith [sq_nonneg (|k|-1), sq_abs k, mul_pos hk (show 0 < e+4 by linarith)]
  refine ⟨hpos, ?_⟩
  by_contra! hneg
  have heq := congrArg (fun x => κ*x) hsurf
  linarith only [heq, mul_pos hq hneg, mul_nonneg hκ hpos.le]

theorem entry_form (e k κ : ℝ) (s : ℂ) :
    let U := B e s (I*k) (I*κ)
    U.a.re = 0 ∧ U.b.re = 0 ∧ U.a.im = -κ + κ^2*k ∧ U.b.im = -k-κ ∧
    U.c.re = (2*κ*k - 1 + κ^2)*s.re ∧ U.c.im = κ*e + (2*κ*k-1+κ^2)*s.im := by
  simp [B, sq, Complex.mul_re, Complex.mul_im]
  ring_nf
  simp

/-- The two signs are chosen before complexifying the parameter chart.
At Re s = 0 the imaginary parts reinforce each other, since e > -4
forces a positive energy there. -/
theorem slope_avoids {e k : ℝ} {s : ℂ} (he : -4 < e) (hk : |k| ≤ 1)
    (hs : ‖s‖ = 1) (hsurf : 2*(1+k^2)*s.im = -(k*e)) :
    let U := B e s (I*k) (I*slope k)
    U.a ≠ 0 ∧ U.b ≠ 0 ∧ ∀ x : ℝ, U.val 0 x ≠ 0 := by
  let κ := slope k
  let U := B e s (I*k) (I*κ)
  obtain ⟨hκ, hκ0, hκ1⟩ := slope_bounds hk
  obtain ⟨har,hbr,hai,hbi,hcr,hci⟩ := entry_form e k κ s
  change κ^2 = 1/9 at hκ
  change 0 ≤ κ*k at hκ0
  change κ*k ≤ 1/3 at hκ1
  have hq : 2*κ*k - 1 + κ^2 < 0 := by linarith
  have ha : κ * U.a.im < 0 := by
    change κ * (B e s (I*k) (I*κ)).a.im < 0
    rw [hai]
    nlinarith [mul_pos (show 0 < κ^2 by linarith) (show 0 < 1-κ*k by linarith)]
  have hb : κ * U.b.im < 0 := by
    change κ * (B e s (I*k) (I*κ)).b.im < 0
    rw [hbi]
    linarith
  change U.a ≠ 0 ∧ U.b ≠ 0 ∧ ∀ x : ℝ, U.val 0 x ≠ 0
  refine ⟨fun ha0 => ?_, fun hb0 => ?_, fun x hx => ?_⟩
  · simp [ha0] at ha
  · simp [hb0] at hb
  let X := Real.exp (-(2*π*x))
  have hX : 0 < X := Real.exp_pos _
  have hray : Harper.ray 0 x = -(X:ℂ) := by
    unfold X
    rw [Harper.ray_eq, Complex.ofReal_exp]
    unfold Harper.phase
    push_cast
    ring_nf
  rw [Laurent.val, hray, inv_neg, ← Complex.ofReal_inv] at hx
  have hr := congrArg Complex.re hx
  have hi := congrArg Complex.im hx
  change U.a.re = 0 at har
  change U.b.re = 0 at hbr
  change U.c.re = (2*κ*k-1+κ^2)*s.re at hcr
  simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_re, neg_zero, mul_zero, sub_zero, har, hbr, hcr, zero_mul,
    add_zero] at hr
  have hr0 : s.re = 0 := (mul_eq_zero.mp hr).resolve_left hq.ne
  obtain ⟨he0, hsgn⟩ := stationary_sign he hs hr0 hκ0 hsurf
  have hc : 0 < κ*U.c.im := by
    change 0 < κ*(B e s (I*k) (I*κ)).c.im
    rw [hci]
    linarith only [mul_pos (show 0 < κ^2 by linarith) he0,
      mul_nonneg_of_nonpos_of_nonpos hq.le hsgn]
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.zero_im, neg_zero, mul_zero, zero_add] at hi
  have hh := congrArg (fun y => κ*y) hi
  linarith only [hh, hc, mul_neg_of_neg_of_pos ha hX, mul_neg_of_neg_of_pos hb (inv_pos.mpr hX)]

/-- The sheared scalar operator on the chart centered at the real k,
with v = (complex energy, s, t) allowed to vary in a fixed neighborhood. -/
def scalar (k : ℝ) (v : Params) (h τ : ℝ) (u : ℂ → ℂ) : ℝ → ℂ :=
  let l := I * slope k
  difference h (ratio (upper l v) h τ) (companion (upper l v) (lower l v) h τ v.1) u

theorem local_coercivity {e k : ℝ} {s : ℂ} (he : -4 < e) (hk : |k| ≤ 1)
    (hs : ‖s‖ = 1) (hsurf : 2*(1+k^2)*s.im = -(k*e)) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ᶠ v in 𝓝 ((e:ℂ),s,I*k),
      ∀ h : ℝ, h ≤ h₀ → ∀ τ : ℝ, |τ| ≤ h/2 →
        ∀ (u : ℂ → ℂ) (C d : ℝ), OnStrip u (-h) h C d → π < d →
          c * energy u (h/2) (2*π) ≤
            (∫ x : ℝ, conj (u x) * scalar k v h τ u x).re ∧
          ((∀ x : ℝ, scalar k v h τ u x = 0) → ∀ x : ℝ, u x = 0) := by
  obtain ⟨ha, hb, hu⟩ := slope_avoids he hk hs hsurf
  obtain ⟨δ, h₀, hδ, hδ', hh, hnb⟩ := local_window (l := I*slope k)
    (w := ((e:ℂ),s,I*k)) (by simpa using he) ha hb hu
  refine ⟨δ/8, h₀, by positivity, hh, ?_⟩
  filter_upwards [hnb] with v hv
  intro h hsmall τ hτ u C d hstrip hd
  obtain ⟨ε, w, hε⟩ := hv.2 h hsmall τ hτ
  exact ⟨w.coercive hstrip hd hδ hδ' hv.1 hε, w.kernel_eq_zero hstrip hd hδ hδ' hv.1 hε⟩

end CriticalAMO.HalfShift.Chart
