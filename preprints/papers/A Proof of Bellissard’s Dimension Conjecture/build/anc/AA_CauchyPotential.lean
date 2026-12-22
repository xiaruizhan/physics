module

public import AA_CauchyCut
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convolution
import Mathlib.Tactic.FunProp

/-! # Uniform Cauchy potentials of compactly supported data -/

@[expose] public section
noncomputable section
namespace CriticalAMO.CauchyCut
open MeasureTheory Filter Topology Complex Set Metric
open scoped Pointwise

def pot (f : ℂ → ℂ) (r : ℝ) (x : ℂ) := ∫ t, f t * scale r (x-t)
def smooth (f : ℂ → ℂ) (r : ℝ) (x : ℂ) := ∫ t, (mass r (x-t) : ℂ) * f t
def dterm (f : ℂ → ℂ) (r : ℝ) (x t : ℂ) := f t • dscale r (x-t)

variable {f : ℂ → ℂ} {r : ℝ}

theorem pot_integrable (hf : Continuous f) (hs : HasCompactSupport f) (r : ℝ) (x : ℂ) :
    Integrable (fun t => f t * scale r (x-t)) := by
  apply (hf.mul ((continuous_scale r).comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
  exact hs.mul_right

theorem dterm_cont (hf : Continuous f) (r : ℝ) (x : ℂ) : Continuous (dterm f r x) := by
  unfold dterm
  have hd := continuous_dscale r
  fun_prop

theorem dterm_integrable (hf : Continuous f) (hs : HasCompactSupport f) (r : ℝ) (x : ℂ) :
    Integrable (dterm f r x) := by
  refine (dterm_cont hf r x).integrable_of_hasCompactSupport ?_
  apply HasCompactSupport.intro hs.isCompact
  intro t ht
  ext v
  simp [dterm,image_eq_zero_of_notMem_tsupport ht]

theorem pot_deriv (hf : Continuous f) (hs : HasCompactSupport f) (r : ℝ) (x : ℂ) :
    HasFDerivAt (pot f r) (∫ t, dterm f r x t) x := by
  obtain ⟨C,hC⟩ := (((isCompact_closedBall x 1).prod hs.isCompact).image (continuous_fst.sub continuous_snd)).exists_bound_of_continuousOn
    (continuous_dscale r).continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => f t * scale r (y-t)) (F' := dterm f r)
    (bound := fun t => ‖f t‖ * C)
    (ball_mem_nhds x zero_lt_one)
    (.of_forall fun y => (pot_integrable hf hs r y).aestronglyMeasurable)
    (pot_integrable hf hs r x) (dterm_integrable hf hs r x).aestronglyMeasurable
    (.of_forall fun t y hy => ?_)
    ((hf.integrable_of_hasCompactSupport hs).norm.mul_const C)
    (.of_forall fun t y _ => ?_)
  · by_cases ht : t ∈ tsupport f
    · rw [dterm,norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _ ⟨(y,t),⟨ball_subset_closedBall hy,ht⟩,rfl⟩)
        (norm_nonneg _)
    · simp [dterm,image_eq_zero_of_notMem_tsupport ht]
  · have h : HasFDerivAt (fun z : ℂ => scale r (z-t)) (dscale r (y-t)) y := by
      simpa using! (scale_deriv r (y-t)).comp y ((hasFDerivAt_id y).sub (hasFDerivAt_const t y))
    exact h.const_smul (f t)

theorem pot_dbar (hf : Continuous f) (hs : HasCompactSupport f) (r : ℝ) (x : ℂ) :
    I * fderiv ℝ (pot f r) x 1 - fderiv ℝ (pot f r) x I = 2 * I * smooth f r x := by
  have hi := dterm_integrable hf hs r x
  rw [(pot_deriv hf hs r x).fderiv,ContinuousLinearMap.integral_apply hi,
      ContinuousLinearMap.integral_apply hi,smooth,← integral_const_mul,
      ← integral_sub ((hi.apply_continuousLinearMap 1).const_mul I)
        (hi.apply_continuousLinearMap I), ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  change I * (f t * dscale r (x-t) 1) - f t * dscale r (x-t) I = _
  linear_combination f t * dbar_scale r (x-t)

theorem increment (hf : Continuous f) (hs : HasCompactSupport f)
    {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M) (hr : 0 < r) (x : ℂ) :
    dist (pot f (r/2) x) (pot f r x) ≤ M * (r * ∫ z, diff 1 z) := by
  rw [dist_eq_norm,pot,pot,← integral_sub (pot_integrable hf hs _ _) (pot_integrable hf hs _ _),
    ← integral_diff hr,← integral_sub_left_eq_self (diff r) volume x,← integral_const_mul]
  apply norm_integral_le_of_norm_le (((diff_integrable hr).comp_sub_left x).const_mul M)
  refine .of_forall fun t => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)

theorem smooth_error (hf : Continuous f) (hs : HasCompactSupport f)
    {ε : ℝ} (hr : 0 < r) (hu : ∀ x y, dist x y < r → dist (f x) (f y) ≤ ε)
    (x : ℂ) : dist (smooth f r x) (total * f x) ≤ total * ε := by
  have hi : Integrable (fun t => mass r (x-t)) :=
    ((continuous_mass r).integrable_of_hasCompactSupport (compact_mass hr)).comp_sub_left x
  have hc : Integrable (fun t => (mass r (x-t) : ℂ) * f t) := by
    apply Continuous.integrable_of_hasCompactSupport _ hs.mul_left
    have hh := continuous_mass r
    fun_prop
  have he : (∫ t, mass r (x-t)) = total :=
    (integral_sub_left_eq_self (mass r) volume x).trans (integral_mass hr)
  have ht : Integrable (fun t => (mass r (x-t) : ℂ)) := hi.ofReal
  rw [dist_eq_norm,smooth,← he,← integral_complex_ofReal,← integral_mul_const,
    ← integral_sub hc (ht.mul_const (f x)),← integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.mul_const ε)
  refine .of_forall fun t => ?_
  rw [← mul_sub,norm_mul,Complex.norm_real, Real.norm_eq_abs]
  by_cases hd : r ≤ ‖x-t‖
  · simp [(scaled_outside hr hd).2]
  have hm : 0 ≤ mass r (x-t) := mul_nonneg (sq_nonneg _) (bump_nonneg _)
  rw [abs_of_nonneg hm,← dist_eq_norm,dist_comm]
  exact mul_le_mul_of_nonneg_left (hu x t (by rwa [dist_eq_norm,← not_le])) hm

def rad (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem rad_pos (n : ℕ) : 0 < rad n := by unfold rad; positivity

theorem rad_tendsto : Tendsto rad atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem smooth_limit (hf : Continuous f) (hs : HasCompactSupport f) :
    TendstoUniformly (fun n => smooth f (rad n)) (fun x => total * f x) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  have he : 0 < ε / total / 2 := by have := total_pos; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hf) _ he
  filter_upwards [rad_tendsto.eventually_lt_const hδ] with n hn x
  rw [dist_comm]
  refine (smooth_error hf hs (rad_pos n) (fun _ _ hy => (h (hy.trans hn)).le) x).trans_lt ?_
  have := total_pos
  field_simp
  linarith

def potential (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  limUnder atTop fun n => pot f (rad n) x

theorem pot_error (hf : Continuous f) (hs : HasCompactSupport f)
    {M : ℝ} (hb : ∀ t, ‖f t‖ ≤ M) (n : ℕ) (x : ℂ) :
    dist (pot f (rad n) x) (potential f x) ≤
      M * (∫ z, diff 1 z) * rad n / (1 - 1/2) := by
  have hh (i : ℕ) : dist (pot f (rad i) x) (pot f (rad (i+1)) x) ≤
      M * (∫ z, diff 1 z) * (1/2)^i := by
    rw [dist_comm,show rad (i+1) = rad i / 2 by unfold rad; rw [pow_succ]; ring]
    exact (increment hf hs hb (rad_pos i) x).trans_eq (by unfold rad; ring)
  have ht := cauchySeq_of_le_geometric (f := fun i => pot f (rad i) x)
    _ _ (by norm_num) hh
  exact dist_le_of_le_geometric_of_tendsto (f := fun i => pot f (rad i) x)
    _ _ (by norm_num) hh (tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ht)) n

theorem potential_limit (hf : Continuous f) (hs : HasCompactSupport f) :
    TendstoUniformly (fun n => pot f (rad n)) (potential f) atTop := by
  obtain ⟨M,hb⟩ := hs.exists_bound_of_continuous hf
  have hh : Tendsto (fun n => M * (∫ z, diff 1 z) * rad n / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using (rad_tendsto.const_mul (M * ∫ z, diff 1 z)).div_const (1 - 1/2)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hh.eventually_lt_const hε] with n hn x
  rw [dist_comm]
  exact (pot_error hf hs hb _ _).trans_lt hn

theorem continuous_potential (hf : Continuous f) (hs : HasCompactSupport f) :
    Continuous (potential f) :=
  (potential_limit hf hs).continuous <| Eventually.frequently <| .of_forall fun n =>
    continuous_iff_continuousAt.mpr fun x => (pot_deriv hf hs (rad n) x).continuousAt

end CriticalAMO.CauchyCut
