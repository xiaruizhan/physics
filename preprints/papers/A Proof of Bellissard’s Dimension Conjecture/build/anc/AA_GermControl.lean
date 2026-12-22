module

public import AA_CohomologyBound
public import AA_ProjectiveGerm

/-! # Holomorphic germs with uniform parameter-Lipschitz control -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Filter Set Metric
open scoped Topology NNReal

variable {X E F : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {x : X} {f : X → ℂ → E} {g : X → ℂ → F}

/-- One base disc for a whole neighborhood of the parameter.
The Lipschitz loss may depend on the center and the fixed frequency. -/
structure Control (x : X) (f : X → ℂ → E) : Prop where
  cont : ContinuousAt (Function.uncurry f) (x,0)
  diff : ∀ᶠ p : X × ℂ in 𝓝 (x,0), DifferentiableAt ℂ (f p.1) p.2
  lip : ∃ K : ℝ≥0, ∀ᶠ p : (X × X) × ℂ in 𝓝 ((x,x),0),
    dist (f p.1.1 p.2) (f p.1.2 p.2) ≤ (K:ℝ)*dist p.1.1 p.1.2

theorem Control.pair (hf : Control x f) (hg : Control x g) :
    Control x (fun p z => (f p z,g p z)) := by
  refine ⟨hf.cont.prodMk hg.cont,(hf.diff.and hg.diff).mono (fun _ h => h.1.prodMk h.2),?_⟩
  obtain ⟨K,hK⟩ := hf.lip
  obtain ⟨L,hL⟩ := hg.lip
  refine ⟨max K L,?_⟩
  filter_upwards [hK,hL] with p a b
  rw [Prod.dist_eq,NNReal.coe_max,max_mul_of_nonneg _ _ dist_nonneg]
  exact max_le_max a b

theorem Control.apply [CompleteSpace F] (hf : Control x f) {A : E → F} (ha : AnalyticAt ℂ A (f x 0)) :
    Control x (fun p z => A (f p z)) := by
  have hd : ∀ᶠ p : X × ℂ in 𝓝 (x,0), AnalyticAt ℂ A (f p.1 p.2) :=
    hf.cont.eventually ha.eventually_analyticAt
  refine ⟨ha.continuousAt.comp (f := Function.uncurry f) hf.cont, (hd.and hf.diff).mono (fun p h =>
    h.1.differentiableAt.comp p.2 h.2),?_⟩
  obtain ⟨K,hK⟩ := hf.lip
  obtain ⟨L,S,hS,hL⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have h₁ : ContinuousAt (fun p : (X × X) × ℂ => f p.1.1 p.2) ((x,x),0) :=
    hf.cont.comp (x := ((x,x),(0:ℂ))) (f := fun p : (X × X) × ℂ => (p.1.1,p.2)) (by fun_prop)
  have h₂ : ContinuousAt (fun p : (X × X) × ℂ => f p.1.2 p.2) ((x,x),0) :=
    hf.cont.comp (x := ((x,x),(0:ℂ))) (f := fun p : (X × X) × ℂ => (p.1.2,p.2)) (by fun_prop)
  refine ⟨L*K,?_⟩
  filter_upwards [hK,h₁.preimage_mem_nhds hS,h₂.preimage_mem_nhds hS] with p h hp hq
  rw [NNReal.coe_mul,mul_assoc]
  exact (hL.dist_le_mul _ hp _ hq).trans (mul_le_mul_of_nonneg_left h L.coe_nonneg)

theorem parameter (x : E) :
    Control x (fun p _ => p) :=
  ⟨continuous_fst.continuousAt,Eventually.of_forall fun _ => differentiableAt_const _,
    1,Eventually.of_forall fun _ => by simp⟩

theorem coordinate (x : X) : Control x (fun _ z => z) :=
  ⟨continuous_snd.continuousAt,Eventually.of_forall fun _ => differentiableAt_id,
    0,Eventually.of_forall fun _ => by simp⟩

end CriticalAMO.EndParam
