module

public import AA_RotationJet
public import AA_JointCycle
public import AA_Secant

/-! # Rigidity of secants from periodic approximants in a single smooth chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet
open ConePairing ConeBridge Joint Filter
open Tangent (c0 p0 q0 horizontal vertical Jet paramJet)
open Complex (I)
open scoped Real Topology NNReal

/-- Height is k.  The first coordinate is e near the Harper slice and
the angle a in the charts centered off that slice. The last argument
of the velocities is the slope in the chosen chart, not an energy. -/
structure Chart where
  energy : ℝ → ℝ → ℝ
  phase : ℝ → ℝ → ℂ
  de : ℝ → ℝ → ℝ → ℂ
  ds : ℝ → ℝ → ℝ → ℂ

namespace Chart
variable (C : Chart)

def velocity (x k d : ℝ) : Jet :=
  paramJet (C.phase x k) (I*k) (C.de x k d) (C.ds x k d) I

def surface (x k : ℝ) : Prop :=
  ‖C.phase x k‖ = 1 ∧
  (C.energy x k:ℂ)*C.phase x k*(I*k) + (1-(I*k)^2)*(C.phase x k ^ 2-1) = 0

/-- Continuity is required only at the limiting point, and the two
coordinate derivatives there use exactly the Laurent normalization. -/
structure Adapted (x k : ℝ) : Prop where
  onSurface : C.surface x k
  ce : ContinuousAt (fun p : ℝ × ℝ => C.energy p.1 p.2) (x,k)
  cs : ContinuousAt (fun p : ℝ × ℝ => C.phase p.1 p.2) (x,k)
  cv : ∀ d : ℝ, ContinuousAt (fun p : ℝ × ℝ × ℝ => C.velocity p.1 p.2.1 p.2.2) (x,k,d)
  velocity_eq : ∀ d : ℝ, C.velocity x k d =
    (d:ℂ) • horizontal (C.energy x k) (C.phase x k) (I*k) +
      vertical (C.energy x k) (C.phase x k) (I*k)

/-- No periodic approximations, covariance measures, or slopes are
postulated at the irrational limit. -/
def Center (r x k d : ℝ) : Prop :=
  C.surface x k ∧ ∃ (q : ℕ) (p : ℕ → Circle) (D E V : ℕ → Mat), 0 < q ∧
    Set.InjOn p {i | i < q} ∧ (∀ i < q, rot r (p i) = p (i+1)) ∧ p q = p 0 ∧
    Periodic.Cycle q (F (C.energy x k) (C.phase x k) k ∘ p)
      (N (C.energy x k) (C.phase x k) k ∘ p) (eval z (C.velocity x k d) ∘ p) D E V ∧
    (D q).trace = 0

variable {C} {h x k d : ℝ}

theorem Center.accepted (hm : C.Center h x k d) :
    accepts h (C.energy x k) (C.phase x k) k (C.velocity x k d) := by
  obtain ⟨⟨hs,hS⟩, q, p, D, E, V, hq, hp, hr, hper, hc, ht⟩ := hm
  exact attained_of_laurent_cycle hq hp hr hper hs rfl hS (by simp)
    Circle.norm_coe (C.velocity x k d) hc ht

theorem Adapted.limit (hc : C.Adapted x k) {r u a t : ℕ → ℝ}
    (hm : ∀ n, C.Center (r n) (u n) (a n) (t n))
    (hr : Tendsto r atTop (𝓝 h)) (hu : Tendsto u atTop (𝓝 x))
    (ha : Tendsto a atTop (𝓝 k)) (ht : Tendsto t atTop (𝓝 d)) :
    accepts h (C.energy x k) (C.phase x k) k (C.velocity x k d) := by
  refine accepts.limit (a := r) (b := fun n => C.energy (u n) (a n))
    (u := fun n => C.phase (u n) (a n)) (r := a)
    (D := fun n => C.velocity (u n) (a n) (t n))
    (.of_forall fun n => (hm n).accepted) hr ?_ ?_ ha ?_
  · exact hc.ce.tendsto.comp (hu.prodMk_nhds ha)
  · exact hc.cs.tendsto.comp (hu.prodMk_nhds ha)
  · have hδ := (hc.cv d).tendsto.comp (hu.prodMk_nhds (ha.prodMk_nhds ht))
    simp only [Function.comp_def] at hδ
    exact hδ

theorem Adapted.unique (hc : C.Adapted x k) (hh : Irrational h) {c : ℝ}
    (ha : accepts h (C.energy x k) (C.phase x k) k (C.velocity x k c)) :
    UniqueModelTangent C.Center h x k c := by
  intro r u a t d hm hr hu hb ht
  have hd := hc.limit hm hr hu hb ht
  rw [hc.velocity_eq d] at hd
  rw [hc.velocity_eq c] at ha
  exact RotationJet.unique hh hc.onSurface.1 hc.onSurface.2 hd ha

/-- If there are no possible limits the statement about model sequences
is vacuous. The next result supplies actual attainment from approximation. -/
theorem Adapted.rigid (hc : C.Adapted x k) (hh : Irrational h) :
    ∃ c, UniqueModelTangent C.Center h x k c := by
  by_cases hex : ∃ d, accepts h (C.energy x k) (C.phase x k) k (C.velocity x k d)
  · obtain ⟨d,hd⟩ := hex
    exact ⟨d, hc.unique hh hd⟩
  · refine ⟨0, ?_⟩
    intro r u a t d hm hr hu hb ht
    exact (hex ⟨d,hc.limit hm hr hu hb ht⟩).elim

theorem Adapted.differentiable {f : ℝ → ℝ} {L : ℝ≥0}
    (hc : C.Adapted (f k) k) (hh : Irrational h)
    (hg : ∀ᶠ z in 𝓝[≠] k, ModelSecantApprox C.Center L h (f k) (f z) k z) :
    DifferentiableAt ℝ f k := by
  obtain ⟨_, hu⟩ := hc.rigid hh
  exact (hu.hasDerivAt hg).differentiableAt

end Chart
end CriticalAMO.RotationJet
