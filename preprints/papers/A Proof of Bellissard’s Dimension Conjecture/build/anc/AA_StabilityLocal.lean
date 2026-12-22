module

public import AA_StabilityCollar

/-! # Fixed-coordinate local Lipschitz calculus with parameters on the genuine surface -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy CriticalAMO.Orientation
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

theorem params_injective : Function.Injective params := by
  rintro ⟨e,s,k,_,_⟩ ⟨e',s',k',_,_⟩ he
  simp only [params,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  rfl

scoped instance pointMetric : MetricSpace Point :=
  MetricSpace.induced params params_injective inferInstance

theorem isom : Isometry params := fun _ _ => rfl

variable {E G : Type*} [MetricSpace E] [MetricSpace G]
  {p : Point} {z : ℂ} {f : Point → ℂ → E} {g : Point → ℂ → G}

structure Local (p : Point) (z : ℂ) (f : Point → ℂ → E) : Prop where
  cont : ContinuousAt (Function.uncurry f) (p,z)
  lip : ∃ K : ℝ≥0, ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((p,p),z),
    dist (f q.1.1 q.2) (f q.1.2 q.2) ≤ (K:ℝ)*dist q.1.1 q.1.2

theorem Local.pair (a : Local p z f) (b : Local p z g) :
    Local p z (fun q w => (f q w,g q w)) := by
  obtain ⟨K,hK⟩ := a.lip
  obtain ⟨L,hL⟩ := b.lip
  refine ⟨a.cont.prodMk b.cont,max K L,?_⟩
  filter_upwards [hK,hL] with q hu hv
  rw [Prod.dist_eq,NNReal.coe_max,max_mul_of_nonneg _ _ dist_nonneg]
  exact max_le_max hu hv

theorem Local.apply (a : Local p z f) {u : E → G} {S : Set E} {L : ℝ≥0}
    (hs : S ∈ 𝓝 (f p z)) (hl : LipschitzOnWith L u S) :
    Local p z (fun q w => u (f q w)) := by
  obtain ⟨K,hK⟩ := a.lip
  have h₁ : ContinuousAt (fun q : (Point × Point) × ℂ => f q.1.1 q.2) ((p,p),z) :=
    a.cont.comp (x := ((p,p),z)) (f := fun q : (Point × Point) × ℂ => (q.1.1,q.2)) (by fun_prop)
  have h₂ : ContinuousAt (fun q : (Point × Point) × ℂ => f q.1.2 q.2) ((p,p),z) :=
    a.cont.comp (x := ((p,p),z)) (f := fun q : (Point × Point) × ℂ => (q.1.2,q.2)) (by fun_prop)
  refine ⟨(hl.continuousOn.continuousAt hs).comp (f := Function.uncurry f) a.cont,L*K,?_⟩
  filter_upwards [hK,h₁.preimage_mem_nhds hs,h₂.preimage_mem_nhds hs] with q ht hu hv
  rw [NNReal.coe_mul,mul_assoc]
  exact (hl.dist_le_mul _ hu _ hv).trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)

theorem param (p : Point) (z : ℂ) : Local p z (fun q _ => params q) :=
  ⟨(isom.continuous.comp continuous_fst).continuousAt,1,
    Eventually.of_forall fun _ => by simp [isom.dist_eq]⟩

theorem independent {u : ℂ → E} (p : Point) (ha : ContinuousAt u z) :
    Local p z (fun _ => u) :=
  ⟨ha.comp (f := Prod.snd) continuousAt_snd,0,Eventually.of_forall fun _ => by simp⟩

end CriticalAMO.Stability
