module

public import AA_GermControl

/-! # Families in the small-divisor equation -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Filter Set Metric Cohomology
open scoped Topology NNReal

variable {X E : Type*} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : X} {f : X → ℂ → E}

theorem centered (hd : DifferentiableAt ℂ (f x) 0) (K : ℝ≥0)
    (hb : ∀ᶠ p : (X × X) × ℂ in 𝓝 ((x,x),0),
      dist (f p.1.1 p.2) (f p.1.2 p.2) ≤ (K:ℝ)*dist p.1.1 p.1.2) :
    ContinuousAt (Function.uncurry f) (x,0) := by
  have hc : ContinuousAt (fun p : X × ℂ => ((p.1,x),p.2)) (x,0) := by fun_prop
  have he : ContinuousAt (fun p : X × ℂ => (K:ℝ)*dist p.1 x + dist (f x p.2) (f x 0))
      (x,0) := by
    exact ContinuousAt.add (by fun_prop)
      ((hd.continuousAt.comp (x := (x,(0:ℂ))) continuousAt_snd).dist continuousAt_const)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hc.eventually hb,he.eventually_lt continuousAt_const
    (show (K:ℝ)*dist x x + dist (f x 0) (f x 0) < ε by simpa)] with p h h'
  exact (dist_triangle _ (f x p.2) _).trans_lt ((add_le_add_left h _).trans_lt h')

theorem assemble (hd : ∀ᶠ p : X × ℂ in 𝓝 (x,0), DifferentiableAt ℂ (f p.1) p.2)
    (K : ℝ≥0) (hb : ∀ᶠ p : (X × X) × ℂ in 𝓝 ((x,x),0),
      dist (f p.1.1 p.2) (f p.1.2 p.2) ≤ (K:ℝ)*dist p.1.1 p.1.2) :
    Control x f := ⟨centered hd.self_of_nhds K hb, hd,K,hb⟩

theorem common (hf : Control x f) (h₀ : ∀ᶠ p in 𝓝 x, f p 0 = 0) :
    ∃ (R : ℝ≥0) (K : ℝ≥0), 0 < R ∧
      (∀ p ∈ ball x (R:ℝ), DifferentiableOn ℂ (f p) (closedBall 0 R) ∧ f p 0 = 0) ∧
      (∀ p ∈ ball x (R:ℝ), ∀ q ∈ ball x (R:ℝ), ∀ z ∈ closedBall (0:ℂ) R,
        ‖f p z - f q z‖ ≤ (K:ℝ)*dist p q) := by
  obtain ⟨K,hK⟩ := hf.lip
  obtain ⟨a,ha,ha'⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hf.diff.and (continuousAt_fst.eventually h₀))
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.eventually_iff.mp hK
  let R : ℝ≥0 := ⟨min a b,le_min ha.le hb.le⟩
  have hr : 0 < R := NNReal.coe_pos.mp (lt_min ha hb)
  refine ⟨R,K,hr,?_,?_⟩
  · intro p hp
    have hm (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) : (p,z) ∈ closedBall (x,0) a := by
      rw [mem_closedBall,Prod.dist_eq]
      exact (max_le (mem_ball.mp hp).le (mem_closedBall.mp hz)).trans (min_le_left _ _)
    exact ⟨fun z hz => (ha' (hm z hz)).1.differentiableWithinAt,
      (ha' (hm 0 (mem_closedBall_self R.coe_nonneg))).2⟩
  intro p hp q hq z hz
  rw [← dist_eq_norm]
  apply hb' (show ((p,q),z) ∈ closedBall ((x,x),0) b from ?_)
  rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq]
  exact (max_le (max_le (mem_ball.mp hp).le (mem_ball.mp hq).le)
    (mem_closedBall.mp hz)).trans (min_le_right _ _)

/-- The zero-mode normalization and the equation hold on common
neighborhoods, not just pointwise as germs. -/
theorem Control.solve [CompleteSpace E] {h : ℝ}
    (hf : Control x f) (hs : Gauss.SmallDivisor h) (h₀ : ∀ᶠ p in 𝓝 x, f p 0 = 0) :
    ∃ u : X → ℂ → E, Control x u ∧ (∀ᶠ p in 𝓝 x, u p 0 = 0) ∧
      ∀ᶠ p : X × ℂ in 𝓝 (x,0), u p.1 (rotation h * p.2) - u p.1 p.2 = f p.1 p.2 := by
  obtain ⟨R,K,hr,h₁,h₂⟩ := common hf h₀
  let u := fun p => operator h R (f p)
  have hR := NNReal.coe_pos.mpr hr
  have hx (p) (hp : p ∈ ball x (R:ℝ)) :=
    operator_spec hs hr (h₁ p hp).1 (h₁ p hp).2
  have ht : ∀ᶠ p : X × ℂ in 𝓝 (x,0), p.1 ∈ ball x (R:ℝ) ∧ p.2 ∈ ball 0 (R:ℝ) :=
    (continuousAt_fst.eventually (ball_mem_nhds _ hR)).and
      (continuousAt_snd.eventually (ball_mem_nhds _ hR))
  refine ⟨u,?_,eventually_of_mem (ball_mem_nhds _ hR) (fun p hp => (hx p hp).2.1),
    ht.mono fun p hp => (hx p.1 hp.1).2.2 _ hp.2⟩
  let B : ℝ≥0 := ⟨∑' n, loss h n,tsum_nonneg fun _ => by unfold loss; positivity⟩
  refine assemble (ht.mono fun p hp =>
    ((hx p.1 hp.1).1.analyticAt_of_mem (by rw [eball_coe]; exact hp.2)).differentiableAt) (B*K) ?_
  filter_upwards [ball_mem_nhds ((x,x),(0:ℂ)) (half_pos hR)] with p hp
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right] at hp
  have hq : p.1.1 ∈ ball x (R:ℝ) := mem_ball.mpr (hp.1.1.trans (half_lt_self hR))
  have hr' : p.1.2 ∈ ball x (R:ℝ) := mem_ball.mpr (hp.1.2.trans (half_lt_self hR))
  rw [dist_eq_norm,NNReal.coe_mul,mul_assoc]
  exact operator_diff hs hr (h₁ _ hq).1 (h₁ _ hq).2 (h₁ _ hr').1 (h₁ _ hr').2
    (mul_nonneg K.coe_nonneg dist_nonneg)
    (fun z hz => h₂ _ hq _ hr' z (sphere_subset_closedBall hz)) hp.2.le

end CriticalAMO.EndParam
