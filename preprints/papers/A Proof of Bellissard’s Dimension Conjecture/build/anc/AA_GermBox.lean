module

public import AA_GermControl

/-! # Uniform vertical contraction and horizontal Lipschitz control -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open ProjectiveGerm Filter Set Metric
open scoped Topology NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x : X} {A : X × ℂ → ℂ} {c η : ℂ} {r R : ℝ} {K : ℝ≥0}

structure Region (A : X × ℂ → ℂ) (x : X) (c : ℂ) (r R : ℝ) (K : ℝ≥0) : Prop where
  base_pos : 0 < r
  fiber_pos : 0 < R
  diff : ∀ p ∈ ball x r, ∀ v ∈ closedBall c R, DifferentiableAt ℂ A (p,v)
  maps : ∀ p ∈ ball x r, ∀ v ∈ closedBall c R, A (p,v) ∈ closedBall c R
  lip : ∀ p ∈ ball x r, ∀ u ∈ closedBall c R, ∀ v ∈ closedBall c R,
    dist (A (p,u)) (A (p,v)) ≤ (1/2)*dist u v
  param : ∀ p ∈ ball x r, ∀ q ∈ ball x r, ∀ v ∈ closedBall c R,
    dist (A (p,v)) (A (q,v)) ≤ (K:ℝ)*dist p q

theorem region (ha : AnalyticAt ℂ A (x,c)) (hc : ∀ᶠ v in 𝓝 c, A (x,v) = c) :
    ∃ r R K, Region A x c r R K := by
  have hi : HasFDerivAt (fun v => (x,v)) (ContinuousLinearMap.inr ℂ X ℂ) c := by
    simpa only [id_eq,Function.comp_def] using! (hasFDerivAt_const (𝕜 := ℂ) x c).prodMk (hasFDerivAt_id (𝕜 := ℂ) c)
  have hd (v : ℂ) : fderiv ℂ A (x,c) (0,v) = 0 := by
    have he := (ha.differentiableAt.hasFDerivAt.comp c hi).unique
      ((hasFDerivAt_const c c).congr_of_eventuallyEq hc)
    exact DFunLike.congr_fun he v
  have hsmall := ha.hasStrictFDerivAt.isLittleO.def (show (0:ℝ) < 1/2 by norm_num)
  obtain ⟨K,S,hS,hK⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have hS' : ∀ᶠ y in 𝓝 (x,c), y ∈ S := hS
  have hf : ∀ᶠ p : (X × ℂ) × (X × ℂ) in 𝓝 ((x,c),(x,c)),
      AnalyticAt ℂ A p.1 ∧ p.1 ∈ S ∧ p.2 ∈ S :=
    (continuousAt_fst.eventually ha.eventually_analyticAt).and
      ((continuousAt_fst.eventually hS').and (continuousAt_snd.eventually hS'))
  obtain ⟨R,hR,hbound⟩ := nhds_basis_closedBall.eventually_iff.mp (hsmall.and hf)
  have hmem {p q : X} {u v : ℂ} (hp : dist p x ≤ R) (hq : dist q x ≤ R)
      (hu : u ∈ closedBall c R) (hv : v ∈ closedBall c R) :
      ((p,u),(q,v)) ∈ closedBall ((x,c),(x,c)) R := by
    simp only [mem_closedBall,Prod.dist_eq]
    exact max_le (max_le hp (mem_closedBall.mp hu)) (max_le hq (mem_closedBall.mp hv))
  have hlip {p : X} {u v : ℂ} (hp : dist p x ≤ R)
      (hu : u ∈ closedBall c R) (hv : v ∈ closedBall c R) :
      dist (A (p,u)) (A (p,v)) ≤ (1/2)*dist u v := by
    have h := (hbound (hmem hp hp hu hv)).1
    change ‖A (p,u)-A (p,v)-fderiv ℂ A (x,c) ((p,u)-(p,v))‖ ≤
      (1/2)*‖(p,u)-(p,v)‖ at h
    rw [show (p,u)-(p,v) = ((0,u-v) : X × ℂ) by simp,hd,sub_zero,
      Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
    simpa only [dist_eq_norm] using h
  have ht : Tendsto (fun p => A (p,c)) (𝓝 x) (𝓝 c) := by
    have hcont := ha.continuousAt.comp (x := x) (f := fun p => (p,c))
      (continuousAt_id.prodMk continuousAt_const)
    simpa only [Function.comp_def,hc.self_of_nhds] using hcont.tendsto
  obtain ⟨r,hr,hbase⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ball_mem_nhds x hR) (ht (ball_mem_nhds c (half_pos hR))))
  have hw (p) (hp : p ∈ ball x r) : dist p x ≤ R := (mem_ball.mp (hbase hp).1).le
  refine ⟨r,R,K,hr,hR,fun p hp v hv =>
    (hbound (hmem (hw p hp) (hw p hp) hv hv)).2.1.differentiableAt,?_,
    fun p hp _ hu _ hv => hlip (hw p hp) hu hv,?_⟩
  · intro p hp v hv
    have h₁ := hlip (hw p hp) hv (mem_closedBall_self hR.le)
    have h₂ : dist (A (p,c)) c < R/2 := (hbase hp).2
    refine mem_closedBall.mpr ((dist_triangle _ (A (p,c)) _).trans ?_)
    linarith only [h₁,h₂,mem_closedBall.mp hv]
  intro p hp q hq v hv
  obtain ⟨h₁,h₂⟩ := (hbound (hmem (hw p hp) (hw q hq) hv hv)).2.2
  simpa [Prod.dist_eq] using hK.dist_le_mul (p,v) h₁ (q,v) h₂

end CriticalAMO.EndParam
