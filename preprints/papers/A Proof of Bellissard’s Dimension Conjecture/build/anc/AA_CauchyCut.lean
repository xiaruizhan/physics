module

public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! # An elementary regularization of the Cauchy fundamental solution -/

@[expose] public section
noncomputable section
namespace CriticalAMO.CauchyCut
open Filter Topology Complex Set
open scoped ComplexConjugate

def profile (t : ℝ) : ℝ := if t ≤ 1 then 2-t else t⁻¹
def slope (t : ℝ) : ℝ := if t ≤ 1 then -1 else -(t^2)⁻¹

theorem profile_deriv (t : ℝ) : HasDerivAt profile (slope t) t := by
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => 2-y) (-1) x := by
    simpa using (hasDerivAt_id' x).const_sub 2
  have hq {x : ℝ} (hx : 1 ≤ x) : profile x = x⁻¹ := by
    rcases hx.eq_or_lt with rfl|h
    · norm_num [profile]
    exact ite_eq_right (not_le.mpr h)
  rcases lt_trichotomy t 1 with h|rfl|h
  · rw [slope,ite_eq_left h.le]
    apply (hp t).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx using ite_eq_left (le_of_lt hx)
  · rw [slope,ite_eq_left le_rfl,← hasDerivWithinAt_univ,← (show Iic (1:ℝ) ∪ Ici 1 = univ from Iic_union_Ici)]
    apply HasDerivWithinAt.union
    · exact (hp 1).hasDerivWithinAt.congr (fun x hx => ite_eq_left (show x ≤ 1 from hx))
        (ite_eq_left (show (1:ℝ) ≤ 1 from le_rfl))
    have hh : HasDerivAt (fun y : ℝ => y⁻¹) (-1) 1 := by simpa using hasDerivAt_inv (one_ne_zero (α := ℝ))
    exact hh.hasDerivWithinAt.congr (fun _ hx => hq hx) (hq le_rfl)
  · rw [slope,ite_eq_right (not_le.mpr h)]
    apply (hasDerivAt_inv (zero_lt_one.trans h).ne').congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx using hq (le_of_lt hx)

theorem continuous_slope : Continuous slope := by
  apply continuous_if_le continuous_id continuous_const continuous_const.continuousOn
  · apply ContinuousOn.neg
    apply (continuousOn_id.pow 2).inv₀
    intro x hx
    exact pow_ne_zero _ (lt_of_lt_of_le zero_lt_one (show 1 ≤ x from hx)).ne'
  · intro x hx
    change x = 1 at hx
    simp [hx]

def kernel (z : ℂ) := conj z * (profile (normSq z) : ℂ)
def bump (z : ℂ) : ℝ := 2 * max (1-normSq z) 0

def nder (z : ℂ) : ℂ →L[ℝ] ℝ :=
  (z.re • reCLM + z.re • reCLM) + (z.im • imCLM + z.im • imCLM)

theorem nder_spec (z : ℂ) : HasFDerivAt normSq (nder z) z := by
  have hr := reCLM.hasFDerivAt (x := z)
  have hi := imCLM.hasFDerivAt (x := z)
  exact (hr.mul hr).add (hi.mul hi)

def dker (z : ℂ) : ℂ →L[ℝ] ℂ :=
  conj z • ofRealCLM.comp (slope (normSq z) • nder z) +
    (profile (normSq z) : ℂ) • conjCLE.toContinuousLinearMap

theorem kernel_deriv (z : ℂ) : HasFDerivAt kernel (dker z) z := by
  have hr := (profile_deriv (normSq z)).comp_hasFDerivAt z (nder_spec z)
  exact conjCLE.hasFDerivAt.mul (ofRealCLM.hasFDerivAt.comp z hr)

theorem continuous_kernel : Continuous kernel :=
  continuous_iff_continuousAt.mpr fun z => (kernel_deriv z).continuousAt

theorem continuous_dker : Continuous dker := by
  have hp : Continuous profile :=
    continuous_iff_continuousAt.mpr fun z => (profile_deriv z).continuousAt
  have hs := continuous_slope
  unfold dker nder
  fun_prop

theorem continuous_bump : Continuous bump := by
  unfold bump
  fun_prop

theorem profile_id (t : ℝ) : profile t + t * slope t = 2 * max (1-t) 0 := by
  unfold profile slope
  by_cases h : t ≤ 1
  · rw [ite_eq_left h,ite_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    ring
  · rw [ite_eq_right h,ite_eq_right h,max_eq_right (sub_nonpos.mpr (le_of_not_ge h))]
    have ht : t ≠ 0 := (lt_trans zero_lt_one (lt_of_not_ge h)).ne'
    field_simp
    ring

theorem dbar (z : ℂ) :
    I * dker z 1 - dker z I = 2 * I * (bump z : ℂ) := by
  rw [bump,← profile_id]
  simp [dker,nder]
  have h : ((z.re:ℂ) + z.im * I) * conj z = (normSq z:ℂ) := by
    rw [re_add_im,mul_conj]
  linear_combination 2 * I * (slope (normSq z) : ℂ) * h -
    2 * conj z * (slope (normSq z) : ℂ) * z.im * Complex.I_sq

theorem bump_nonneg (z : ℂ) : 0 ≤ bump z := by
  unfold bump
  positivity

theorem outside {z : ℂ} (h : 1 ≤ ‖z‖) : kernel z = z⁻¹ ∧ bump z = 0 := by
  have hz : 1 ≤ normSq z := by rw [← Complex.sq_norm]; nlinarith
  have he : profile (normSq z) = (normSq z)⁻¹ := by
    unfold profile
    split
    · rename_i hh
      rw [le_antisymm hh hz]
      norm_num
    · rfl
  have hf : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h)
  constructor
  · rw [kernel,he,ofReal_inv,← mul_conj]
    have hn : conj z ≠ 0 := by simpa
    field_simp
  · rw [bump,max_eq_right (sub_nonpos.mpr hz),mul_zero]

def scale (r : ℝ) (z : ℂ) : ℂ := r⁻¹ • kernel (r⁻¹ • z)
def mass (r : ℝ) (z : ℂ) : ℝ := (r⁻¹)^2 * bump (r⁻¹ • z)

theorem scaled_outside {z : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖z‖) :
    scale r z = z⁻¹ ∧ mass r z = 0 := by
  have hh : 1 ≤ ‖r⁻¹ • z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr), inv_mul_eq_div]
    exact (one_le_div hr).mpr h
  obtain ⟨ha,hb⟩ := outside hh
  rw [scale,ha,mass,hb,mul_zero,real_smul,real_smul]
  simp
  rw [mul_comm z⁻¹, inv_mul_cancel_left₀ (by exact_mod_cast hr.ne')]

def dscale (r : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  r⁻¹ • (dker (r⁻¹ • z)).comp (r⁻¹ • ContinuousLinearMap.id ℝ ℂ)

theorem scale_deriv (r : ℝ) (z : ℂ) : HasFDerivAt (scale r) (dscale r z) z :=
  ((kernel_deriv _).comp z
    ((r⁻¹ • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt)).const_smul r⁻¹

theorem continuous_scale (r : ℝ) : Continuous (scale r) :=
  continuous_iff_continuousAt.mpr fun z => (scale_deriv r z).continuousAt

theorem continuous_dscale (r : ℝ) : Continuous (dscale r) := by
  have hd := continuous_dker
  unfold dscale
  fun_prop

theorem continuous_mass (r : ℝ) : Continuous (mass r) := by
  have hd := continuous_bump
  unfold mass
  fun_prop

theorem dbar_scale (r : ℝ) (z : ℂ) :
    I * dscale r z 1 - dscale r z I = 2 * I * (mass r z : ℂ) := by
  let w := r⁻¹ • z
  change I * (r⁻¹ • dker w (r⁻¹ • (1 : ℂ))) - (r⁻¹ • dker w (r⁻¹ • I)) =
    2 * I * (((r⁻¹)^2 * bump w : ℝ) : ℂ)
  rw [map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination (r⁻¹ : ℝ) ^ 2 * dbar w

open MeasureTheory Metric

def total : ℝ := ∫ z, bump z

theorem compact_bump : HasCompactSupport bump := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 1)
  intro x hx
  exact (outside (not_le.mp (by simpa only [mem_closedBall,dist_zero_right] using hx)).le).2

theorem total_pos : 0 < total :=
  integral_pos_of_integrable_nonneg_ne_zero (x := 0) continuous_bump
    (continuous_bump.integrable_of_hasCompactSupport compact_bump) bump_nonneg
    (by norm_num [bump])

variable {r : ℝ}

theorem integral_mass (hr : 0 < r) : (∫ z, mass r z) = total := by
  unfold mass total
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume bump hr.le,
    Complex.finrank_real_complex,smul_eq_mul,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]

theorem compact_mass (hr : 0 < r) : HasCompactSupport (mass r) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) r)
  intro x hx
  exact (scaled_outside hr (not_le.mp (by simpa only [mem_closedBall,dist_zero_right] using hx)).le).2

def diff (r : ℝ) (z : ℂ) : ℝ := ‖scale (r/2) z - scale r z‖

theorem diff_integrable (hr : 0 < r) : Integrable (diff r) := by
  have hc := ((continuous_scale (r/2)).sub (continuous_scale r)).norm
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_closedBall (0:ℂ) r)
  intro x hx
  have ht : r ≤ ‖x‖ := (not_le.mp (by simpa only [mem_closedBall,dist_zero_right] using hx)).le
  change ‖scale (r/2) x - scale r x‖ = 0
  simp only [(scaled_outside hr ht).1,(scaled_outside (half_pos hr) ((half_lt_self hr).le.trans ht)).1,
    sub_self,norm_zero]

theorem diff_scale (hr : 0 < r) (z : ℂ) : diff r z = r⁻¹ * diff 1 (r⁻¹ • z) := by
  rw [diff,diff]
  conv_rhs =>
    lhs
    rw [← abs_of_pos (inv_pos.mpr hr),← Real.norm_eq_abs]
  rw [← norm_smul]
  simp only [scale,inv_one,inv_inv,div_eq_mul_inv,mul_inv_rev,smul_sub,smul_smul,
    one_mul,mul_one,mul_comm]

theorem integral_diff (hr : 0 < r) :
    (∫ z, diff r z) = r * ∫ z, diff 1 z := by
  simp_rw [diff_scale hr]
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume (diff 1) hr.le,
    Complex.finrank_real_complex,smul_eq_mul]
  field_simp

end CriticalAMO.CauchyCut
