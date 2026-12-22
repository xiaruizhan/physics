module

public import AA_OrientationEntries
public import AA_OrientationSmooth

/-! # Local signed readout including k = 0 -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding ConePositive
open Monodromy (Point)
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

namespace Aligned

variable {U : Mat} {b : Samples} {q : Point} (a : Aligned b q U)
include a

theorem ne : U.det ≠ 0 := fun h => a.det.ne (by rw [h,Complex.zero_re])

theorem xc : X b * U = U * X (physicalSamples q) := by
  rw [X,sub_mul,a.at0,a.atHalf,← mul_sub]
  rfl

theorem cc : C b * U = U * C (physicalSamples q) := by
  rw [C,add_mul,a.at0,a.atHalf,← mul_add]
  rfl

theorem yc : Y b * U = U * Y (physicalSamples q) := by
  rw [Y,sub_mul,add_mul,a.atQuarter,a.cc,← mul_add,← mul_sub]
  rfl

theorem ksq : kSq b = q.k^2 := by
  have ha := congrArg Matrix.det a.yc
  rw [det_mul,det_mul,mul_comm U.det] at ha
  rw [kSq,mul_right_cancel₀ a.ne ha,physical_Y]
  simp [det_fin_two,Complex.mul_re,Complex.mul_im]
  ring

theorem energy : E b = q.e := by
  have ht : b.2.2 = U * (physicalSamples q).2.2 * U⁻¹ := by
    rw [show (physicalSamples q).2.2 = Chart.matrix q (1/4) by rfl,
      ← a.atQuarter,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr a.ne),mul_one]
  rw [E,ht,trace_mul_comm,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr a.ne),
    one_mul,physical_E,Complex.ofReal_re]

theorem k : K b = (8*r q.k*weight U)*q.k := by
  have he := bracket_trans a.xc a.yc
  rw [physical_K] at he
  rw [K,skew_entry a.real a.det he]
  ring

theorem u : S b = (8*r q.k*weight U)*(4*(1+q.k^2)*q.s.re) := by
  have he := bracket_trans a.xc (bracket_trans a.xc a.cc)
  rw [physical_S] at he
  rw [S,skew_entry a.real a.det he,pow_succ (r _) 2,
    show r q.k^2 = 1+q.k^2 from Real.sq_sqrt (by positivity)]
  ring

theorem magnitude : D b = q.k^2 + (4*(1+q.k^2)*q.s.re)^2 := by
  have hu : q.s.re^2 + q.s.im^2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,q.phase_unit,one_pow]
  have hv := congrArg (fun t : ℝ => t^2) (AntiDecay.surface_im q.phase_unit q.surface)
  rw [D,a.ksq,a.energy]
  linear_combination -(16*(1+q.k^2)^2)*hu + 4*hv

theorem magnitude_pos : 0 < D b := by
  by_cases hk : q.k = 0
  · rw [D,a.energy,a.ksq,hk]
    norm_num
  rw [a.magnitude]
  positivity

theorem sum_sq : (K b)^2 + (S b)^2 = (8*r q.k*weight U)^2 * D b := by
  rw [a.k,a.u,a.magnitude]
  ring

theorem weight_sign : 8*r q.k*weight U < 0 :=
  mul_neg_of_pos_of_neg (mul_pos (by norm_num) (r_pos _)) (weight_neg a.real a.det)

theorem sum_pos : 0 < (K b)^2 + (S b)^2 := by
  rw [a.sum_sq]
  exact mul_pos (sq_pos_of_ne_zero a.weight_sign.ne) a.magnitude_pos

theorem read_factor : factor b = (8*r q.k*weight U)⁻¹ := by
  have hn := a.weight_sign.ne
  have hd := a.magnitude_pos.ne'
  rw [factor,a.sum_sq,show D b / ((8*r q.k*weight U)^2 * D b) = ((8*r q.k*weight U)⁻¹)^2
    by field_simp,Real.sqrt_sq_eq_abs,abs_of_neg (inv_lt_zero.mpr a.weight_sign),neg_neg]

theorem readout : read b = params q := by
  have hk : factor b*K b = q.k := by
    rw [a.read_factor,a.k,inv_mul_cancel_left₀ a.weight_sign.ne]
  have hr : factor b*S b / (4*(1+kSq b)) = q.s.re := by
    rw [a.read_factor,a.u,inv_mul_cancel_left₀ a.weight_sign.ne,a.ksq,
      mul_div_cancel_left₀ _ (by positivity)]
  have hi : -(q.k*E b)/(2*(1+kSq b)) = q.s.im := by
    rw [a.ksq,a.energy,← AntiDecay.surface_im q.phase_unit q.surface,
      mul_div_cancel_left₀ _ (by positivity)]
  simp only [read,params,hk,hr,hi,Complex.re_add_im]
  rw [a.energy]

theorem smooth : ContDiffAt ℝ 1 read b :=
  read_smooth a.magnitude_pos a.sum_pos (by rw [a.ksq]; positivity)

end Aligned
end CriticalAMO.Orientation
