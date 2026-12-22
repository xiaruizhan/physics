module

public import AA_W4Loop
public import AA_WindingContinuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Signed finite-chart data at zero frequency -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet
open RealWinding
open Monodromy (Point)

variable {p : P}

theorem phase_zero (p : P) : phase 0 p = untwisted p := by
  simp [phase,twist,Angle.phase]

theorem physical_zero (p : P) : physical 0 p = energy p := by
  by_cases hk : coupling p.2 = 0
  · simp [physical,hk]
  rw [physical,ite_eq_right hk,phase_zero]
  simp only [untwisted,Energy.phase,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,zero_mul,mul_one,add_zero,zero_add]
  unfold Energy.r
  field_simp

private theorem r_strict (k : ℝ) (he : energy p ∈ Ioo (0:ℝ) 4) :
    Energy.r (energy p) k ^ 2 < 1 := by
  have h : |Energy.r (energy p) k| < 1 := by
    rw [Energy.r,abs_div,abs_neg,abs_mul,abs_of_pos he.1,
      abs_of_pos (by positivity : 0 < 2*(1+k^2)),div_lt_iff₀ (by positivity)]
    by_cases hk : k = 0
    · rw [hk]; norm_num
    have ht := mul_lt_mul_of_pos_right he.2 (abs_pos.mpr hk)
    nlinarith [sq_nonneg (|k|-1),sq_abs k]
  exact (sq_lt_one_iff_abs_lt_one _).mpr h

theorem phase_pos (hp : p ∈ cell) (he : energy p ∈ Ioo (0:ℝ) 4) :
    0 < (point 0 p hp).s.re := by
  change 0 < (phase 0 p).re
  rw [phase_zero]
  simpa [untwisted,Energy.phase] using Real.sqrt_pos.mpr (sub_pos.mpr (r_strict (coupling p.2) he))

theorem chart_det (v : Point) (x : ℝ) : (Chart.matrix v x).det = 1 := by
  have he := congrArg Matrix.det (RealUpper.base_transfer v.e v.s v.k x)
  rw [Matrix.det_mul,Matrix.det_mul,show (RealUpper.raw v.e v.s v.k x).det = 1 from v.sl x,
    one_mul] at he
  exact mul_left_cancel₀ (RealUpper.base_unit _).ne_zero (he.trans (mul_one _).symm)

theorem phase_re (x : ℝ) : (GaussianEnd.phase x).re = cos (2*π*x) := by
  have hz : GaussianEnd.phase x = Complex.exp (((2*π*x:ℝ):ℂ)*Complex.I) := by
    unfold GaussianEnd.phase
    push_cast
    rfl
  rw [hz,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]

theorem chart_re (v : Point) (x : ℝ) : (lin (Chart.matrix v x)).re = v.e/2 - cos (2*π*x) := by
  rw [Chart.lin_eq,Chart.center,phase_re]
  simp [Complex.mul_re,Complex.mul_im,-Complex.ofReal_cos]

theorem chart_im {v : Point} (x : ℝ) (hs : 0 < v.s.re) : (lin (Chart.matrix v x)).im < 0 := by
  rw [Chart.lin_eq,Chart.center]
  simp [Complex.mul_re,Complex.mul_im,mul_pos (ConePositive.r_pos _) hs]

end CriticalAMO.Winding
