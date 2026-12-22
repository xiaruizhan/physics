module

public import AA_StabilityLocal

/-! # Passing from joint neighborhoods to a compact rectangle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {E : Type*} [MetricSpace E] {p : Point} {S : Set ℂ} {f : Point → ℂ → E}

def Uniform (p : Point) (S : Set ℂ) (f : Point → ℂ → E) :=
  ∃ L : ℝ≥0, ∀ᶠ q : Point × Point in 𝓝 (p,p), ∀ z ∈ S,
    dist (f q.1 z) (f q.2 z) ≤ (L:ℝ)*dist q.1 q.2

theorem uniform (hs : IsCompact S) (ha : ∀ z ∈ S, Local p z f) : Uniform p S f := by
  apply hs.induction_on (p := fun t => Uniform p t f)
  · exact ⟨0,Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro s t h ⟨L,hL⟩
    exact ⟨L,hL.mono (fun _ ht z hz => ht z (h hz))⟩
  · rintro s t ⟨K,hK⟩ ⟨L,hL⟩
    refine ⟨max K L,?_⟩
    filter_upwards [hK,hL] with q a b z hz
    rw [NNReal.coe_max,max_mul_of_nonneg _ _ dist_nonneg]
    exact hz.elim (fun h => (a z h).trans (le_max_left _ _))
      (fun h => (b z h).trans (le_max_right _ _))
  intro z hz
  obtain ⟨K,hK⟩ := (ha z hz).lip
  rw [nhds_prod_eq] at hK
  obtain ⟨U,hU,V,hV,h⟩ := mem_prod_iff.mp hK
  refine ⟨V,mem_nhdsWithin_of_mem_nhds hV,K,eventually_of_mem hU ?_⟩
  exact fun q hq w hw => h (show (q,w) ∈ U ×ˢ V from ⟨hq,hw⟩)

end CriticalAMO.Stability
