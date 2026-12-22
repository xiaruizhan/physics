module

public import AA_CauchyPotential
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Tactic.Linarith

/-! # Cauchy potentials at infinity

Off the support, the regularized potentials stabilize locally.  Their
real derivatives satisfy the Cauchy–Riemann equation there.  A uniform
inverse-distance bound gives the missing point in the reciprocal chart.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.CauchyCut
open MeasureTheory Filter Topology Complex Set Metric Bornology

variable {f : ℂ → ℂ} {x : ℂ} {r : ℝ}

theorem pot_eq_outside (hr : 0 < r) (hx : ∀ t, f t ≠ 0 → r ≤ ‖x-t‖) :
    pot f r x = ∫ t, f t * (x-t)⁻¹ := by
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  by_cases ht : f t = 0
  · simp [ht]
  · simp [(scaled_outside hr (hx t ht)).1]

theorem potential_eq_outside (hf : Continuous f) (hs : HasCompactSupport f)
    (hr : 0 < r) (hx : ∀ t, f t ≠ 0 → r ≤ ‖x-t‖) :
    potential f x = ∫ t, f t * (x-t)⁻¹ := by
  refine tendsto_nhds_unique ((potential_limit hf hs).tendsto_at x) (tendsto_const_nhds.congr' ?_)
  filter_upwards [rad_tendsto.eventually_lt_const hr] with n hn
  exact (pot_eq_outside (rad_pos n) (fun t ht => hn.le.trans (hx t ht))).symm

theorem smooth_eq_zero_outside (hr : 0 < r) (hx : ∀ t, f t ≠ 0 → r ≤ ‖x-t‖) :
    smooth f r x = 0 := by
  unfold smooth
  apply integral_eq_zero_of_ae
  refine .of_forall fun t => ?_
  by_cases ht : f t = 0
  · simp [ht]
  · simp [(scaled_outside hr (hx t ht)).2]

theorem differentiableAt_potential (hf : Continuous f) (hs : HasCompactSupport f)
    (hx : x ∉ tsupport f) : DifferentiableAt ℂ (potential f) x := by
  obtain ⟨d,hd,hball⟩ := Metric.isOpen_iff.mp (isClosed_tsupport f).isOpen_compl x hx
  have hp := half_pos hd
  have hsep (y : ℂ) (hy : y ∈ ball x (d/2)) (t : ℂ) (ht : f t ≠ 0) : d/2 ≤ ‖y-t‖ := by
    have htx : d ≤ dist t x := le_of_not_gt fun h => hball (mem_ball.mpr h) (subset_tsupport f ht)
    have h := dist_triangle t y x
    rw [dist_comm t y,dist_eq_norm y t] at h
    linarith [mem_ball.mp hy]
  have he : potential f =ᶠ[𝓝 x] pot f (d/2) := by
    filter_upwards [ball_mem_nhds x hp] with y hy
    exact (potential_eq_outside hf hs hp (hsep y hy)).trans (pot_eq_outside hp (hsep y hy)).symm
  refine DifferentiableAt.congr_of_eventuallyEq ?_ he
  refine differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨(pot_deriv hf hs _ x).differentiableAt,?_⟩
  have h := pot_dbar hf hs (d/2) x
  rw [smooth_eq_zero_outside hp (hsep x (mem_ball_self hp)),mul_zero] at h
  rw [smul_eq_mul]
  exact (sub_eq_zero.mp h).symm

theorem potential_bound (hf : Continuous f) (hs : HasCompactSupport f)
    (hp : 0 < ‖x‖) (hx : ∀ t, f t ≠ 0 → 2 * ‖t‖ ≤ ‖x‖) :
    ‖potential f x‖ ≤ (2 * ∫ t, ‖f t‖) * ‖x⁻¹‖ := by
  have hr := half_pos hp
  have hsep (t : ℂ) (ht : f t ≠ 0) : ‖x‖/2 ≤ ‖x-t‖ := by
    linarith [hx t ht, norm_sub_norm_le x t]
  rw [potential_eq_outside hf hs hr hsep,mul_comm (2 : ℝ),mul_assoc,← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((hf.integrable_of_hasCompactSupport hs).norm.mul_const (2 * ‖x⁻¹‖))
  refine .of_forall fun t => ?_
  by_cases ht : f t = 0
  · simp [ht]
  rw [norm_mul,norm_inv,norm_inv,← div_eq_mul_inv (2 : ℝ),← inv_div]
  exact mul_le_mul_of_nonneg_left
    ((inv_le_inv₀ (hr.trans_le (hsep t ht)) hr).mpr (hsep t ht)) (norm_nonneg _)

theorem potential_isBigO (hf : Continuous f) (hs : HasCompactSupport f) :
    potential f =O[cobounded ℂ] (fun z => z⁻¹) := by
  obtain ⟨R,hR⟩ := hs.isCompact.exists_bound_of_continuousOn continuous_id.continuousOn
  apply Asymptotics.IsBigO.of_bound (2 * ∫ t, ‖f t‖)
  filter_upwards [eventually_cobounded_le_norm (2 * R : ℝ),
    tendsto_norm_cobounded_atTop.eventually_gt_atTop (0 : ℝ)] with z hz hpos
  refine potential_bound hf hs hpos fun t ht => ?_
  exact (mul_le_mul_of_nonneg_left (hR t (subset_tsupport f ht)) (by norm_num : (0 : ℝ) ≤ 2)).trans hz

theorem potential_tendsto_zero (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (potential f) (cobounded ℂ) (𝓝 0) :=
  (potential_isBigO hf hs).trans_tendsto tendsto_inv₀_cobounded

theorem potential_tendsto_zero_cocompact (hf : Continuous f) (hs : HasCompactSupport f) :
    Tendsto (potential f) (cocompact ℂ) (𝓝 0) := by
  rw [← Metric.cobounded_eq_cocompact]
  exact potential_tendsto_zero hf hs

theorem eventually_differentiableAt_potential (hf : Continuous f) (hs : HasCompactSupport f) :
    ∀ᶠ z in cobounded ℂ, DifferentiableAt ℂ (potential f) z := by
  rw [Metric.cobounded_eq_cocompact]
  filter_upwards [hs.isCompact.compl_mem_cocompact] with z hz
  exact differentiableAt_potential hf hs hz

/-- The value at the missing point must be specified: Lean sets `(0 : ℂ)⁻¹ = 0`. -/
def atInfinity (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if z = 0 then 0 else potential f z⁻¹

@[simp] theorem atInfinity_zero (f : ℂ → ℂ) : atInfinity f 0 = 0 := ite_eq_left rfl

theorem atInfinity_ne (f : ℂ → ℂ) (hx : x ≠ 0) : atInfinity f x = potential f x⁻¹ :=
  ite_eq_right hx

theorem analyticAt_infinity (hf : Continuous f) (hs : HasCompactSupport f) :
    AnalyticAt ℂ (atInfinity f) 0 := by
  have hi : Tendsto Inv.inv (𝓝[≠] (0 : ℂ)) (cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [hi.eventually (eventually_differentiableAt_potential hf hs),
        eventually_mem_nhdsWithin] with z hd hz
    have hn : z ≠ 0 := hz
    refine (hd.comp z (differentiableAt_inv hn)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hn] with w hw
    exact atInfinity_ne f hw
  · rw [continuousAt_iff_punctured_nhds,atInfinity_zero]
    refine ((potential_tendsto_zero hf hs).comp hi).congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with z hz
    exact (atInfinity_ne f hz).symm

end CriticalAMO.CauchyCut
