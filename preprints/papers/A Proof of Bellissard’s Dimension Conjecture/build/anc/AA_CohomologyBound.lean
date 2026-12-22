module

public import AA_Cohomology
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Operator bounds for the normalized small-divisor equation on concentric discs -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Cohomology
open Metric Filter Set
open scoped Real Topology NNReal ENNReal

variable {h : ℝ} {R : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [CompleteSpace E] {f g : ℂ → E}

def loss (h : ℝ) (n : ℕ) := ‖(rotation h ^ n - 1)⁻¹‖ * (1/2:ℝ)^n

theorem sum_loss (hs : Gauss.SmallDivisor h) : Summable (loss h) := by
  refine Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)) ?_
  filter_upwards [hs (-Real.log (2/3)) (by
    have := Real.log_neg (by norm_num : (0:ℝ) < 2/3) (by norm_num)
    linarith)] with n hn
  rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log (by norm_num),norm_sub_rev] at hn
  change (2/3:ℝ)^n ≤ ‖rotation h ^ n - 1‖ at hn
  rw [Real.norm_of_nonneg (by unfold loss; positivity : 0 ≤ loss h n),loss,norm_inv,inv_mul_le_iff₀ ((by positivity : 0 < (2/3:ℝ)^n).trans_le hn)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  rw [← mul_pow]
  norm_num

omit [CompleteSpace E] in
theorem coeff_bound (hf : DifferentiableOn ℂ f (closedBall 0 R))
    {B : ℝ} (hb : ∀ z ∈ sphere 0 (R:ℝ), ‖f z‖ ≤ B) (n : ℕ) :
    ‖cauchyPowerSeries f 0 R n‖ ≤ B * (R:ℝ)⁻¹ ^ n := by
  have hc : Continuous (fun θ : ℝ => ‖f (circleMap 0 R θ)‖) :=
    (hf.continuousOn.comp_continuous (continuous_circleMap _ _)
      (fun x => sphere_subset_closedBall (circleMap_mem_sphere _ R.coe_nonneg x))).norm
  have hi := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (show (0:ℝ) ≤ 2*π by positivity) (hc.intervalIntegrable _ _)
    (intervalIntegrable_const (c := B))
    (fun θ _ => hb _ (circleMap_mem_sphere _ R.coe_nonneg θ))
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  refine (norm_cauchyPowerSeries_le _ _ _ _).trans ?_
  rw [abs_of_nonneg R.coe_nonneg]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (inv_mul_le_iff₀ (by positivity : 0 < 2*π)).mpr hi

def operator (h : ℝ) (R : ℝ≥0) (f : ℂ → E) :=
  (solveSeries h (cauchyPowerSeries f 0 R)).sum

theorem operator_spec (hs : Gauss.SmallDivisor h) (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hf₀ : f 0 = 0) :
    HasFPowerSeriesOnBall (operator h R f) (solveSeries h (cauchyPowerSeries f 0 R)) 0 R ∧
    operator h R f 0 = 0 ∧ ∀ z ∈ ball 0 (R:ℝ),
      operator h R f (rotation h * z) - operator h R f z = f z := by
  simpa only [operator,eball_coe] using solve_onBall hs (hf.hasFPowerSeriesOnBall hr) hf₀

theorem operator_diff (hs : Gauss.SmallDivisor h) (hr : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) (hf₀ : f 0 = 0)
    (hg : DifferentiableOn ℂ g (closedBall 0 R)) (hg₀ : g 0 = 0)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ z ∈ sphere 0 (R:ℝ), ‖f z - g z‖ ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ R/2) :
    ‖operator h R f z - operator h R g z‖ ≤ (∑' n, loss h n) * B := by
  have hr' := NNReal.coe_pos.mpr hr
  have hw : z ∈ eball (0 : ℂ) R := by
    rw [eball_coe,mem_ball,dist_zero_right]; linarith
  have he := ((operator_spec hs hr hf hf₀).1.hasSum hw).sub
    ((operator_spec hs hr hg hg₀).1.hasSum hw)
  rw [zero_add] at he
  have hp := HasFPowerSeriesAt.eq_formalMultilinearSeries ((hf.hasFPowerSeriesOnBall hr).sub
    (hg.hasFPowerSeriesOnBall hr)).hasFPowerSeriesAt
      (((hf.sub hg).hasFPowerSeriesOnBall hr).hasFPowerSeriesAt)
  apply he.norm_le_of_bounded ((sum_loss hs).hasSum.mul_right B)
  intro n
  have hn := coeff_bound (hf.sub hg) hb n
  rw [← hp] at hn
  simp only [solveSeries,smul_apply,← smul_sub,norm_smul]
  let p := cauchyPowerSeries f 0 R - cauchyPowerSeries g 0 R
  refine (mul_le_mul_of_nonneg_left ((p n).le_opNorm (fun _ => z)) (norm_nonneg _)).trans ?_
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,loss,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (mul_le_mul_of_nonneg_right hn (pow_nonneg (norm_nonneg z) n)).trans ?_
  rw [mul_assoc,← mul_pow,mul_comm _ B]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((inv_mul_le_iff₀ hr').mpr (by linarith)) _) hB

end CriticalAMO.Cohomology
