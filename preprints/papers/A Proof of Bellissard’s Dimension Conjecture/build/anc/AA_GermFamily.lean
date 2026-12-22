module

public import AA_GermBox
public import AA_GermSolve

/-! # Parameter-dependent invariant directions at a rank-one end -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open ProjectiveGerm Filter Set Metric
open scoped Topology NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {x p q : X} {A : (X × ℂ) × ℂ → ℂ} {c η z : ℂ} {r R : ℝ} {K : ℝ≥0}

def restrict (A : (X × ℂ) × ℂ → ℂ) (p : X) (z : ℂ × ℂ) := A ((p,z.1),z.2)

theorem Region.box (a : Region A (x,0) c r R K) (hp : p ∈ ball x r) :
    Box (restrict A p) c r R := by
  have hm (z : ℂ) (hz : z ∈ ball (0:ℂ) r) : (p,z) ∈ ball (x,0) r := by
    simpa [Prod.dist_eq] using And.intro hp hz
  refine ⟨a.base_pos,a.fiber_pos,?_,fun z hz => a.maps _ (hm _ hz),
    fun z hz => a.lip _ (hm _ hz)⟩
  intro z hz v hv
  exact (a.diff _ (hm z hz) _ hv).comp (z,v) (f := fun w : ℂ × ℂ => ((p,w.1),w.2))
    (by fun_prop)

theorem Region.compare (a : Region A (x,0) c r R K) (hp : p ∈ ball x r)
    (hq : q ∈ ball x r) (hη : ‖η‖ = 1) (hz : z ∈ ball (0:ℂ) r) (n : ℕ) :
    dist (approx (restrict A p) η c n z) (approx (restrict A q) η c n z)
      ≤ 2 * (K:ℝ) * dist p q := by
  induction n generalizing z with
  | zero => simp only [approx,dist_self]; positivity
  | succ n ih =>
    have hp' : (p,z) ∈ ball (x,0) r := by simpa [Prod.dist_eq] using And.intro hp hz
    have hq' : (q,z) ∈ ball (x,0) r := by simpa [Prod.dist_eq] using And.intro hq hz
    have hm := rotate_mem hη hz
    have hv := (a.box hp).approx_mem hη hm n
    have hw := (a.box hq).approx_mem hη hm n
    have h₁ := (a.lip _ hp' _ hv _ hw).trans
      (mul_le_mul_of_nonneg_left (ih hm) (by norm_num))
    have h₂ := a.param _ hp' _ hq' _ hw
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] at h₂
    exact (dist_triangle _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem family (ha : AnalyticAt ℂ A ((x,0),c))
    (hc : ∀ᶠ v in 𝓝 c, A ((x,0),v) = c) (hη : ‖η‖ = 1) :
    ∃ u : X → ℂ → ℂ, Control x u ∧ u x 0 = c ∧
      ∀ᶠ p : X × ℂ in 𝓝 (x,0), u p.1 p.2 = A (p,u p.1 (η*p.2)) := by
  obtain ⟨r,R,K,a⟩ := region ha hc
  let u := fun p => solution (restrict A p) η c
  have hj {p : X} {z : ℂ} (h : (p,z) ∈ ball (x,0) r) :
      p ∈ ball x r ∧ z ∈ ball (0:ℂ) r := by simpa [Prod.dist_eq] using h
  have hr := a.base_pos
  refine ⟨u,?_,(a.box (mem_ball_self hr)).zero hη hc.self_of_nhds,?_⟩
  · refine assemble ?_ (2*K) ?_
    · filter_upwards [ball_mem_nhds (x,(0:ℂ)) hr] with p hp
      obtain ⟨hx,hz⟩ := hj hp
      have b := a.box hx
      have hd : DifferentiableOn ℂ (u p.1) (ball (0:ℂ) r) :=
        (b.uniform hη).tendstoLocallyUniformlyOn.differentiableOn
          (Eventually.of_forall fun n _ ht => (b.approx_diff hη ht n).differentiableWithinAt)
          isOpen_ball
      exact hd.differentiableAt (isOpen_ball.mem_nhds hz)
    filter_upwards [ball_mem_nhds ((x,x),(0:ℂ)) hr] with p hp
    rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hp
    have h₁ := mem_ball.mpr hp.1.1
    have h₂ := mem_ball.mpr hp.1.2
    have hz := mem_ball.mpr hp.2
    rw [NNReal.coe_mul,NNReal.coe_ofNat]
    exact le_of_tendsto (((a.box h₁).tendsto hη hz).dist ((a.box h₂).tendsto hη hz))
      (Eventually.of_forall (a.compare h₁ h₂ hη hz))
  filter_upwards [ball_mem_nhds (x,(0:ℂ)) hr] with p hp
  exact (a.box (hj hp).1).equation hη (hj hp).2

end CriticalAMO.EndParam
