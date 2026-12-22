module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # An analytic invariant projective direction at a rank-one end

If A(0,v) is locally constant equal to c, the equation
u(z) = A(z,u(ηz)) has a unique analytic germ with u(0) = c for |η| = 1.
Strict differentiability gives a contracting box in the vertical
coordinate, without a bound on the derivative in the base coordinate.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ProjectiveGerm
open Filter Set Metric
open scoped Topology

variable {A : ℂ × ℂ → ℂ} {c η : ℂ} {r R : ℝ}

structure Box (A : ℂ × ℂ → ℂ) (c : ℂ) (r R : ℝ) : Prop where
  base_pos : 0 < r
  fiber_pos : 0 < R
  diff : ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ closedBall c R, DifferentiableAt ℂ A (z,v)
  maps : ∀ z ∈ ball (0 : ℂ) r, ∀ v ∈ closedBall c R, A (z,v) ∈ closedBall c R
  lip : ∀ z ∈ ball (0 : ℂ) r, ∀ u ∈ closedBall c R, ∀ v ∈ closedBall c R,
    dist (A (z,u)) (A (z,v)) ≤ (1/2) * dist u v

theorem exists_box (ha : AnalyticAt ℂ A (0,c)) (hc : ∀ᶠ v in 𝓝 c, A (0,v) = c) :
    ∃ r R, Box A c r R := by
  have hder := ha.differentiableAt.hasFDerivAt.comp
    (f := ContinuousLinearMap.inr ℂ ℂ ℂ) c (ContinuousLinearMap.inr ℂ ℂ ℂ).hasFDerivAt
  have hd (v : ℂ) : fderiv ℂ A (0,c) (0,v) = 0 := by
    have he := hder.unique ((hasFDerivAt_const c c).congr_of_eventuallyEq hc)
    exact DFunLike.congr_fun he v
  have hsmall := ha.hasStrictFDerivAt.isLittleO.def (show (0 : ℝ) < 1/2 by norm_num)
  have hf : ∀ᶠ p : (ℂ × ℂ) × (ℂ × ℂ) in 𝓝 ((0,c),(0,c)), AnalyticAt ℂ A p.1 :=
    (continuous_fst.tendsto _).eventually ha.eventually_analyticAt
  obtain ⟨R, hR, hbound⟩ := nhds_basis_closedBall.eventually_iff.mp (hsmall.and hf)
  have hmem {z u v : ℂ} (hz : dist z 0 ≤ R)
      (hu : u ∈ closedBall c R) (hv : v ∈ closedBall c R) :
      ((z,u),(z,v)) ∈ closedBall ((0,c),(0,c)) R := by
    simp only [mem_closedBall, Prod.dist_eq]
    exact max_le (max_le hz (mem_closedBall.mp hu)) (max_le hz (mem_closedBall.mp hv))
  have hlip {z u v : ℂ} (hz : dist z 0 ≤ R)
      (hu : u ∈ closedBall c R) (hv : v ∈ closedBall c R) :
      dist (A (z,u)) (A (z,v)) ≤ (1/2) * dist u v := by
    have h := (hbound (hmem hz hu hv)).1
    change ‖A (z,u) - A (z,v) - fderiv ℂ A (0,c) ((z,u)-(z,v))‖ ≤
      (1/2) * ‖(z,u)-(z,v)‖ at h
    rw [show (z,u)-(z,v) = ((0,u-v) : ℂ × ℂ) by simp, hd, sub_zero,
      Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at h
    simpa only [dist_eq_norm] using h
  have hcont : ContinuousAt (fun z => A (z,c)) 0 :=
    ha.continuousAt.comp (f := fun z => (z,c)) (continuousAt_id.prodMk continuousAt_const)
  have ht : Tendsto (fun z => A (z,c)) (𝓝 0) (𝓝 c) := by
    simpa only [hc.self_of_nhds] using hcont.tendsto
  obtain ⟨r, hr, hbase⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) hR) (ht (ball_mem_nhds c (half_pos hR))))
  have hw (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : dist z 0 ≤ R :=
    (mem_ball.mp (hbase hz).1).le
  refine ⟨r, R, hr, hR, fun z hz v hv =>
    (hbound (hmem (hw z hz) hv hv)).2.differentiableAt, ?_,
    fun z hz _ hu _ hv => hlip (hw z hz) hu hv⟩
  intro z hz v hv
  have h₁ := hlip (hw z hz) hv (mem_closedBall_self hR.le)
  have h₂ : dist (A (z,c)) c < R/2 := (hbase hz).2
  refine mem_closedBall.mpr ((dist_triangle _ (A (z,c)) _).trans ?_)
  linarith only [h₁, h₂, mem_closedBall.mp hv]

theorem rotate_mem (hη : ‖η‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) r) :
    η * z ∈ ball (0 : ℂ) r := by
  simpa only [mem_ball, dist_zero_right, norm_mul, hη, one_mul] using hz

def approx (A : ℂ × ℂ → ℂ) (η c : ℂ) : ℕ → ℂ → ℂ
  | 0, _ => c
  | n+1, z => A (z, approx A η c n (η * z))

def solution (A : ℂ × ℂ → ℂ) (η c z : ℂ) :=
  limUnder atTop (fun n => approx A η c n z)

namespace Box
variable {z : ℂ}

theorem approx_mem (b : Box A c r R) (hη : ‖η‖ = 1) (hz : z ∈ ball (0 : ℂ) r)
    (n : ℕ) : approx A η c n z ∈ closedBall c R := by
  induction n generalizing z with
  | zero => exact mem_closedBall_self b.fiber_pos.le
  | succ n ih => exact b.maps _ hz _ (ih (rotate_mem hη hz))

theorem approx_diff (b : Box A c r R) (hη : ‖η‖ = 1) (hz : z ∈ ball (0 : ℂ) r)
    (n : ℕ) : DifferentiableAt ℂ (approx A η c n) z := by
  induction n generalizing z with
  | zero => exact differentiableAt_const _
  | succ n ih =>
    let B := fun w => (w, approx A η c n (η * w))
    have hb : DifferentiableAt ℂ B z :=
      differentiableAt_id.prodMk ((ih (rotate_mem hη hz)).comp z
        (f := fun w => η * w) (differentiableAt_const _ |>.mul differentiableAt_id))
    exact (b.diff _ hz _ (b.approx_mem hη (rotate_mem hη hz) n)).comp (f := B) z hb

theorem step_bound (b : Box A c r R) (hη : ‖η‖ = 1) (hz : z ∈ ball (0 : ℂ) r)
    (n : ℕ) :
    dist (approx A η c n z) (approx A η c (n+1) z) ≤ R * (1/2)^n := by
  induction n generalizing z with
  | zero =>
    rw [dist_comm, pow_zero, mul_one]
    exact mem_closedBall.mp (b.approx_mem hη hz 1)
  | succ n ih =>
    have hw := rotate_mem hη hz
    refine (b.lip _ hz _ (b.approx_mem hη hw n) _ (b.approx_mem hη hw (n+1))).trans ?_
    rw [pow_succ, ← mul_assoc, mul_comm _ (1 / 2)]
    exact mul_le_mul_of_nonneg_left (ih hw) (by norm_num)

theorem tendsto (b : Box A c r R) (hη : ‖η‖ = 1) (hz : z ∈ ball (0 : ℂ) r) :
    Tendsto (fun n => approx A η c n z) atTop (𝓝 (solution A η c z)) := by
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) R (f := fun n => approx A η c n z)
      (by norm_num) (b.step_bound hη hz))
  rwa [solution, hw.limUnder_eq]

theorem uniform (b : Box A c r R) (hη : ‖η‖ = 1) :
    TendstoUniformlyOn (approx A η c) (solution A η c) atTop (ball (0 : ℂ) r) := by
  have ht : Tendsto (fun n : ℕ => R * (1/2)^n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
        (by norm_num) (by norm_num)).const_mul R).div_const (1 - 1 / 2)
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w hw
  rw [dist_comm]
  exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto (1/2) R (by norm_num)
    (b.step_bound hη hw) (b.tendsto hη hw) n) hn

theorem analytic (b : Box A c r R) (hη : ‖η‖ = 1) :
    AnalyticAt ℂ (solution A η c) 0 := by
  have hd : DifferentiableOn ℂ (solution A η c) (ball (0 : ℂ) r) :=
    (b.uniform hη).tendstoLocallyUniformlyOn.differentiableOn
      (Eventually.of_forall fun n _ hz => (b.approx_diff hη hz n).differentiableWithinAt)
      isOpen_ball
  exact hd.analyticAt (ball_mem_nhds _ b.base_pos)

theorem zero (b : Box A c r R) (hη : ‖η‖ = 1) (hc : A (0,c) = c) :
    solution A η c 0 = c := by
  have hn (n : ℕ) : approx A η c n 0 = c := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [approx, mul_zero, ih, hc]
  exact tendsto_nhds_unique (b.tendsto hη (mem_ball_self b.base_pos))
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hn n).symm))

theorem equation (b : Box A c r R) (hη : ‖η‖ = 1) (hz : z ∈ ball (0 : ℂ) r) :
    solution A η c z = A (z, solution A η c (η * z)) := by
  have hw := rotate_mem hη hz
  have hlim := b.tendsto hη hw
  have hmem := isClosed_closedBall.mem_of_tendsto hlim (Eventually.of_forall (b.approx_mem hη hw))
  have ht := (b.diff _ hz _ hmem).continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := z)).prodMk_nhds hlim)
  exact tendsto_nhds_unique ((b.tendsto hη hz).comp (tendsto_add_atTop_nat 1)) ht

/-- Uniqueness holds even among solutions merely continuous at zero. -/
theorem unique (b : Box A c r R) (hη : ‖η‖ = 1) {v : ℂ → ℂ}
    (hv : ContinuousAt v 0) (hv₀ : v 0 = c)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), v z = A (z,v (η * z))) :
    v =ᶠ[𝓝 0] solution A η c := by
  have hm : ∀ᶠ z in 𝓝 (0 : ℂ), v z ∈ closedBall c R := by
    rw [← hv₀]
    exact hv.tendsto (closedBall_mem_nhds _ b.fiber_pos)
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds (0 : ℂ) b.base_pos) (he.and hm))
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ ball (0 : ℂ) δ) :
      dist (approx A η c n w) (v w) ≤ R * (1/2)^n := by
    induction n generalizing w with
    | zero =>
      rw [dist_comm, pow_zero, mul_one]
      exact mem_closedBall.mp (h hw).2.2
    | succ n ih =>
      have hηw := rotate_mem hη hw
      rw [(h hw).2.1, approx]
      refine (b.lip _ (h hw).1 _ (b.approx_mem hη (h hηw).1 n) _ (h hηw).2.2).trans ?_
      rw [pow_succ, ← mul_assoc, mul_comm _ (1 / 2)]
      exact mul_le_mul_of_nonneg_left (ih _ hηw) (by norm_num)
  have hzero : Tendsto (fun n : ℕ => R * (1/2)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
        (by norm_num) (by norm_num)).const_mul R
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with w hw
  have hle := le_of_tendsto_of_tendsto'
    ((b.tendsto hη (h hw).1).dist (tendsto_const_nhds (x := v w))) hzero
    (fun n => hb n _ hw)
  exact (dist_le_zero.mp hle).symm

end Box

/-- The unique normalized germ for a unit-modulus base rotation.
Local constancy of the projective map on the central fiber suffices. -/
theorem fixed_germ (ha : AnalyticAt ℂ A (0,c)) (hc : ∀ᶠ v in 𝓝 c, A (0,v) = c)
    (hη : ‖η‖ = 1) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ u 0 = c ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), u z = A (z,u (η * z))) ∧
      ∀ v : ℂ → ℂ, ContinuousAt v 0 → v 0 = c →
        (∀ᶠ z in 𝓝 (0 : ℂ), v z = A (z,v (η * z))) → v =ᶠ[𝓝 0] u := by
  obtain ⟨r, R, b⟩ := exists_box ha hc
  exact ⟨_, b.analytic hη, b.zero hη hc.self_of_nhds,
    eventually_of_mem (ball_mem_nhds _ b.base_pos) (fun _ => b.equation hη),
    fun _ => b.unique hη⟩

end CriticalAMO.ProjectiveGerm
