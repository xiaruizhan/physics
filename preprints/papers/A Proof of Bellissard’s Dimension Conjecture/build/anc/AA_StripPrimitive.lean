module

public import AA_HalfShift
public import AA_RectangleBarrier
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Liouville

/-! # Pointwise control via a primitive, without a singular Cauchy kernel -/

@[expose] public section
noncomputable section
namespace CriticalAMO.HalfShift
open Complex Filter MeasureTheory Set Metric
open scoped Topology

variable {f : ℂ → ℂ} {H C d : ℝ} {a b z w : ℂ}

theorem OnStrip.swap (hf : OnStrip f (-H) H C d)
    (ha : |a.im| ≤ H) (hb : |b.im| ≤ H) :
    wedgeIntegral a b f = -wedgeIntegral b a f := by
  have hd : DifferentiableOn ℂ f {v | |v.im| ≤ H} := fun v hv =>
    (hf.holo v (Icc_subset_uIcc (abs_le.mp hv))).differentiableWithinAt
  exact hd.isConservativeOn a b fun v hv =>
    abs_le.mpr (uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb) hv.2)

theorem OnStrip.detour (hf : OnStrip f (-H) H C d)
    (ha : |a.im| ≤ H) (hz : |z.im| ≤ H) (hw : |w.im| ≤ H) :
    wedgeIntegral a w f = wedgeIntegral a z f + wedgeIntegral z w f := by
  have hv (x y t : ℝ) (hy : |y| ≤ H) (ht : |t| ≤ H) :
      IntervalIntegrable (fun r => f (pt x r)) volume y t := by
    apply ContinuousOn.intervalIntegrable
    intro r hr
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.comp (f := fun r => pt x r)
    · exact (hf.holo _ (by rw [pt_im]
                           exact Icc_subset_uIcc
                             (uIcc_subset_Icc (abs_le.mp hy) (abs_le.mp ht) hr))).continuousAt
    unfold pt
    fun_prop
  have hh := hf.line_continuous (Icc_subset_uIcc (abs_le.mp hz))
  have v := intervalIntegral.integral_add_adjacent_intervals
    (hv w.re a.im z.im ha hz) (hv w.re z.im w.im hz hw)
  have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hh.intervalIntegrable z.re w.re) (hh.intervalIntegrable w.re a.re)
  have e := hf.swap (b := pt w.re z.im) ha (by simpa using hz)
  rw [hf.swap ha hz]
  simp only [wedgeIntegral,pt_re,pt_im,smul_eq_mul] at e ⊢
  unfold pt at v h
  rw [← v, ← h, mul_add]
  linear_combination e

theorem OnStrip.primitive (hf : OnStrip f (-H) H C d)
    (ha : |a.im| ≤ H) (hz : |z.im| < H) :
    HasDerivAt (fun w => wedgeIntegral a w f) (f z) z := by
  have hu := isOpen_lt continuous_im.abs (continuous_const (y := H))
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hu z hz
  have hd : DifferentiableOn ℂ f (ball z r) := fun v hv =>
    (hf.holo v (Icc_subset_uIcc (abs_le.mp (le_of_lt (hb hv))))).differentiableWithinAt
  have hp := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn (mem_ball_self hr)
  apply (hp.const_add (wedgeIntegral a z f)).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds z hr] with w hw
  exact hf.detour ha hz.le (le_of_lt (hb hw))

theorem OnStrip.wedge_bound (hf : OnStrip f (-H) H C d)
    (ha : |a.im| ≤ H) (hb : |b.im| ≤ H) :
    ‖wedgeIntegral a b f‖ ≤ (∫ x : ℝ, ‖f (pt x a.im)‖) +
      C * Real.exp (-d * |b.re|) * |b.im-a.im| := by
  apply (norm_add_le _ _).trans
  apply add_le_add
  · refine intervalIntegral.norm_integral_le_integral_norm_uIoc.trans ?_
    exact setIntegral_le_integral (hf.integrable (Icc_subset_uIcc (abs_le.mp ha))).norm
      (ae_of_all _ fun _ => norm_nonneg _)
  · rw [norm_smul,norm_I,one_mul]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    change ‖f (pt b.re t)‖ ≤ _
    simpa only [pt_re] using hf.bound (pt b.re t) (by
      rw [pt_im]
      exact Icc_subset_uIcc
        (uIcc_subset_Icc (abs_le.mp ha) (abs_le.mp hb) (uIoc_subset_uIcc ht)))

theorem OnStrip.wedge_rect (hf : OnStrip f (-H) H C d) (hH : 0 < H)
    {B T : ℝ} (hT : 0 < T)
    (hB : ∀ y : ℝ, |y| = H/2 → (∫ x : ℝ, ‖f (pt x y)‖) ≤ B)
    (hz : |z.im| ≤ H/2) (hx : |z.re| ≤ T) :
    ‖wedgeIntegral (pt (-T) (-(H/2))) z f‖ ≤ B + C * Real.exp (-d * T) * H := by
  let a := pt (-T) (-(H/2))
  have ha : |a.im| = H/2 := by simp [a]; positivity
  have ha' : |a.im| ≤ H := by linarith
  have hc : 0 ≤ C := by simpa using
    (norm_nonneg _).trans (hf.bound 0 (Icc_subset_uIcc (by simp [hH.le])))
  have ht := mul_nonneg hc (Real.exp_pos (-d*T)).le
  apply Barrier.rectangle_bound (a := -T) (b := T) (c := -(H/2)) (d := H/2)
    (f := fun w => wedgeIntegral a w f) (by linarith) (by linarith)
    _ _ _ (abs_le.mp hx) (abs_le.mp hz)
  · intro w _ hw
    exact (hf.primitive ha' (lt_of_le_of_lt (abs_le.mpr hw) (by linarith))).differentiableAt
  intro w _ hw he
  have hw' : |w.im| ≤ H := (abs_le.mpr hw).trans (by linarith)
  have hm : |w.im - a.im| ≤ H :=
    (abs_sub _ _).trans (by linarith [abs_le.mpr hw])
  rcases he with (hl|hr|hb|hu)
  · refine (hf.wedge_bound ha' hw').trans (add_le_add (hB _ ha) ?_)
    rw [hl,abs_neg,abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left hm ht
  · refine (hf.wedge_bound ha' hw').trans (add_le_add (hB _ ha) ?_)
    rw [hr,abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left hm ht
  · refine (hf.wedge_bound ha' hw').trans (add_le_add (hB _ ha) ?_)
    rw [show w.im = a.im by simpa [a] using hb,sub_self,abs_zero,mul_zero]
    exact mul_nonneg ht hH.le
  · rw [hf.swap ha' hw',norm_neg]
    refine (hf.wedge_bound hw' ha').trans
      (add_le_add (hB _ (by rw [hu, abs_of_pos (by positivity)])) ?_)
    rw [show a.re = -T by simp [a],abs_neg,abs_of_pos hT,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hm ht

/-- L¹ data on just two horizontal lines control the interior.
Take the derivative of a primitive based at a receding corner. -/
theorem OnStrip.point_le (hf : OnStrip f (-H) H C d) (hH : 0 < H)
    {B : ℝ} (hB : ∀ y : ℝ, |y| = H/2 → (∫ x : ℝ, ‖f (pt x y)‖) ≤ B)
    (hz : |z.im| ≤ H/4) : ‖f z‖ ≤ B / (H/4) := by
  have ht := ((((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hf.rate))).const_mul C).mul_const H
      ).const_add B).div_const (H/4)
  simp only [Function.comp_def,id_eq,mul_zero,zero_mul,add_zero] at ht
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [eventually_gt_atTop (|z.re| + H/4)] with T hT
  let a := pt (-T) (-(H/2))
  have ha : |a.im| ≤ H := by
    rw [show a.im = -(H/2) by simp [a],abs_neg,abs_of_pos (by positivity)]
    linarith
  have him {w : ℂ} (hw : w ∈ closedBall z (H/4)) : |w.im| ≤ H/2 := by
    have hb := (abs_im_le_norm (w-z)).trans
      (show ‖w-z‖ ≤ H/4 from (dist_eq_norm w z) ▸ mem_closedBall.mp hw)
    rw [sub_im] at hb
    linarith [abs_sub_abs_le_abs_sub w.im z.im]
  have hd : DiffContOnCl ℂ (fun w => wedgeIntegral a w f) (ball z (H/4)) := by
    apply DifferentiableOn.diffContOnCl
    intro w hw
    exact (hf.primitive ha ((him (closure_ball_subset_closedBall hw)).trans_lt
      (by linarith))).differentiableAt.differentiableWithinAt
  rw [← (hf.primitive ha (hz.trans_lt (by linarith))).deriv]
  apply norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hd
  intro w hw
  have hwb := sphere_subset_closedBall hw
  apply hf.wedge_rect hH (by linarith [abs_nonneg z.re]) hB (him hwb)
  have hb := (abs_re_le_norm (w-z)).trans
    (show ‖w-z‖ ≤ H/4 from (dist_eq_norm w z) ▸ mem_closedBall.mp hwb)
  rw [sub_re] at hb
  linarith [abs_sub_abs_le_abs_sub w.re z.re]

/-- (R6), with a numerical constant, by applying the L¹ estimate to the
holomorphic square, not to the squared norm. -/
theorem OnStrip.r6 (hf : OnStrip f (-H) H C d) (hH : 0 < H)
    (hz : |z.im| ≤ H/4) (c : ℝ) :
    ‖f z‖ ^ 2 ≤ 4 * energy f (H/2) c / H := by
  have hsq : OnStrip (fun w => f w ^ 2) (-H) H (C^2) (d+d) := by
    refine ⟨by linarith [hf.rate],fun w hw => (hf.holo w hw).pow 2,?_⟩
    intro w hw
    rw [norm_pow,neg_add,add_mul,Real.exp_add,← sq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf.bound _ hw) _
  have hp : 0 ≤ ∫ x : ℝ, potential c x * ‖f x‖ ^ 2 :=
    integral_nonneg fun x => mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans
      (potential_lower c x)) (sq_nonneg _)
  have hm (y : ℝ) : 0 ≤ ∫ x : ℝ, ‖f (pt x y)‖ ^ 2 :=
    integral_nonneg (fun _ => sq_nonneg _)
  have hb (y : ℝ) (hy : |y| = H/2) :
      (∫ x : ℝ, ‖f (pt x y) ^ 2‖) ≤ energy f (H/2) c := by
    simp only [norm_pow,energy]
    rcases (abs_eq (by positivity : 0 ≤ H/2)).mp hy with rfl|rfl <;>
      linarith [hm (H/2),hm (-(H/2))]
  simpa only [norm_pow, div_div_eq_mul_div, mul_comm] using hsq.point_le hH hb hz

end CriticalAMO.HalfShift
