module

public import AA_GaussDynamics
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Transcendental.Liouville.Measure
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Subexponential small divisors on all Gauss tails (U40)

The metric Diophantine theorem with exponent 3 gives a polynomial
lower bound on the circle chord. It holds on one full-measure set
simultaneously for all iterates, with no uniform cutoff in the iterate.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Filter Real
open scoped Topology

/-- Jordan's inequality applied at the closest multiple of 2π. -/
theorem chord_lower (x : ℝ) (n : ℕ) :
    4 * |x * n - round (x * n)| ≤ ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖ := by
  let m := round (x * n)
  let t := π * (x * n - m)
  have ht : |t| ≤ π / 2 := by
    unfold t
    rw [abs_mul, abs_of_pos pi_pos]
    exact (mul_le_mul_of_nonneg_left (abs_sub_round _) pi_pos.le).trans_eq (by ring)
  have he : (Circle.exp (2 * π * x) : ℂ) ^ n = Circle.exp (2 * t) := by
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul,
      show 2 * t = (n : ℝ) * (2 * π * x) - m * (2 * π) by unfold t; ring,
      Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one]
  rw [he, norm_sub_rev, Circle.coe_exp, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, mul_div_cancel_left₀ _ two_ne_zero,
    abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (Real.mul_abs_le_abs_sin ht) two_pos.le)
  unfold t m
  rw [abs_mul π, abs_of_pos pi_pos]
  field_simp
  ring

theorem chord_pos {x : ℝ} (hi : Irrational x) {n : ℕ} (hn : 0 < n) :
    0 < ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖ :=
  (mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr
    ((hi.mul_natCast hn.ne').ne_int _)))).trans_le (chord_lower x n)

/-- Excluding approximation with exponent three only costs a null set. -/
theorem polynomial_chord {x : ℝ} (hi : Irrational x) (h : ¬ LiouvilleWith 3 x) :
    ∀ᶠ n : ℕ in atTop, 4 / (n : ℝ) ^ 2 ≤ ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖ := by
  have he : ∀ᶠ n : ℕ in atTop,
      ¬ ∃ m : ℤ, x ≠ m / n ∧ |x - m / n| < 1 / (n : ℝ) ^ (3 : ℝ) :=
    not_frequently.mp (fun hf => h ⟨1, hf⟩)
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  have hnr : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  let m := round (x * n)
  have hne : x ≠ m / (n : ℝ) := by simpa using hi.ne_rational m n
  have hb : 1 / (n : ℝ) ^ (3 : ℝ) ≤ |x - m / n| :=
    le_of_not_gt fun hlt => hn ⟨m, hne, hlt⟩
  rw [show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast, sub_div' hnr.ne',
    abs_div, abs_of_pos hnr] at hb
  refine le_trans ?_ (chord_lower x n)
  unfold m at hb
  field_simp at hb ⊢
  exact hb

theorem ae_polynomial_chord : ∀ᵐ x ∂frequencies, ∀ᶠ n : ℕ in atTop,
    4 / (n : ℝ) ^ 2 ≤ ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖ := by
  filter_upwards [ae_irrational_frequency, ae_restrict_of_ae ae_not_liouvilleWith]
    with x hi h
  exact polynomial_chord hi (h 3 (by norm_num))

/-- The cutoff may depend on ε. The exceptional set of frequencies
does not, since the common polynomial estimate works for every ε. -/
def SmallDivisor (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    exp (-ε * n) ≤ ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖

theorem smallDivisor_of_polynomial {x : ℝ} (h : ∀ᶠ n : ℕ in atTop,
    4 / (n : ℝ) ^ 2 ≤ ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖) : SmallDivisor x := by
  intro ε hε
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 ε hε).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [h, ht.eventually (gt_mem_nhds (show (0 : ℝ) < 4 by norm_num)),
    eventually_gt_atTop 0] with n hn hu hn0
  simp only [Function.comp_apply, Real.rpow_two] at hu
  exact le_trans ((le_div_iff₀' (by positivity : 0 < (n : ℝ)^2)).mpr hu.le) hn

/-- The logarithmic formulation in (U40). -/
def U40 (x : ℝ) : Prop :=
  Tendsto (fun n : ℕ => log ‖(Circle.exp (2 * π * x) : ℂ) ^ n - 1‖ / n) atTop (𝓝 0)

theorem SmallDivisor.U40 {x : ℝ} (h : SmallDivisor x) : U40 x := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h (ε/2) (half_pos hε), eventually_gt_atTop 0,
    (tendsto_const_div_atTop_nhds_zero_nat (log 2)).eventually (gt_mem_nhds hε)]
    with n hn hn0 hu
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hl := Real.log_le_log (exp_pos _) hn
  rw [Real.log_exp] at hl
  have hd : ‖1 - (Circle.exp (2 * π * x) : ℂ) ^ n‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one, norm_pow, Circle.norm_coe, one_pow,
      one_add_one_eq_two])
  rw [Real.dist_eq, sub_zero, norm_sub_rev, abs_lt]
  refine ⟨(lt_div_iff₀ hp).mpr ?_, lt_of_le_of_lt
    (div_le_div_of_nonneg_right (Real.log_le_log ((exp_pos _).trans_le hn) hd) hp.le) hu⟩
  linarith only [hl, mul_pos hε hp]

theorem ae_smallDivisor : ∀ᵐ x ∂frequencies, SmallDivisor x :=
  ae_polynomial_chord.mono fun _ h => smallDivisor_of_polynomial h

theorem ae_U40 : ∀ᵐ x ∂frequencies, U40 x :=
  ae_smallDivisor.mono fun _ h => h.U40

theorem ae_polynomial_chord_tails_law : ∀ᵐ x ∂law, ∀ i : ℕ, ∀ᶠ n : ℕ in atTop,
    4 / (n : ℝ) ^ 2 ≤ ‖1 - (Circle.exp (2 * π * step^[i] x) : ℂ) ^ n‖ :=
  ae_all_iff.mpr fun i => (measurePreserving_step.iterate i).quasiMeasurePreserving.ae
    (law_ac.ae_le ae_polynomial_chord)

theorem ae_polynomial_chord_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ, ∀ᶠ n : ℕ in atTop,
    4 / (n : ℝ) ^ 2 ≤ ‖1 - (Circle.exp (2 * π * step^[i] x) : ℂ) ^ n‖ :=
  frequencies_ac.ae_le ae_polynomial_chord_tails_law

theorem ae_smallDivisor_tails_law : ∀ᵐ x ∂law, ∀ i : ℕ, SmallDivisor (step^[i] x) :=
  ae_polynomial_chord_tails_law.mono fun _ h i => smallDivisor_of_polynomial (h i)

theorem ae_smallDivisor_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ, SmallDivisor (step^[i] x) :=
  frequencies_ac.ae_le ae_smallDivisor_tails_law

theorem ae_U40_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ, U40 (step^[i] x) :=
  ae_smallDivisor_tails.mono fun _ h i => (h i).U40

theorem ae_U40_tails_law : ∀ᵐ x ∂law, ∀ i : ℕ, U40 (step^[i] x) :=
  law_ac.ae_le ae_U40_tails

end CriticalAMO.Gauss
