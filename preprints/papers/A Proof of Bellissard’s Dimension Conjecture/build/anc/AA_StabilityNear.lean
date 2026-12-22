module

public import AA_StabilityAlgebra

/-! # Local Lipschitz control of pointwise samples -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {E G : Type*} [MetricSpace E] [MetricSpace G] {p : Point} {u : Point → E} {v : Point → G}

def Near (p : Point) (u : Point → E) := ∃ K S, S ∈ 𝓝 p ∧ LipschitzOnWith K u S

theorem near_of_pair {K : ℝ≥0}
    (ha : ∀ᶠ x : Point × Point in 𝓝 (p,p), dist (u x.1) (u x.2) ≤ (K:ℝ)*dist x.1 x.2) :
    Near p u := by
  rw [nhds_prod_eq] at ha
  obtain ⟨S,hS,T,hT,h⟩ := mem_prod_iff.mp ha
  refine ⟨K,S ∩ T,inter_mem hS hT,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  exact h (show (x,y) ∈ S ×ˢ T from ⟨hx.1,hy.2⟩)

theorem Near.pairs (a : Near p u) :
    ∃ K : ℝ≥0, ∀ᶠ x : Point × Point in 𝓝 (p,p), dist (u x.1) (u x.2) ≤ (K:ℝ)*dist x.1 x.2 := by
  obtain ⟨K,S,hS,h⟩ := a
  refine ⟨K,?_⟩
  filter_upwards [continuousAt_fst.eventually (eventually_mem_set.mpr hS),
    continuousAt_snd.eventually (eventually_mem_set.mpr hS)] with x hx hy
  exact h.dist_le_mul _ hx _ hy

theorem Local.near {f : Point → ℂ → E} {z : ℂ} (a : Local p z f) :
    Near p (fun q => f q z) := by
  obtain ⟨K,hK⟩ := a.lip
  have hc : ContinuousAt (fun x : Point × Point => (x,z)) (p,p) := by fun_prop
  exact near_of_pair (K := K) (hc.eventually hK)

theorem Near.congr (a : Near p u) {w : Point → E} (he : u =ᶠ[𝓝 p] w) : Near p w := by
  obtain ⟨K,hK⟩ := a.pairs
  apply near_of_pair (K := K)
  filter_upwards [hK,continuousAt_fst.eventually he,continuousAt_snd.eventually he] with x hx ha hb
  rwa [← ha,← hb]

theorem Near.comp (a : Near p u) {w : E → G} {L : ℝ≥0} {S : Set E}
    (hs : S ∈ 𝓝 (u p)) (hl : LipschitzOnWith L w S) : Near p (fun q => w (u q)) := by
  obtain ⟨K,T,hT,hk⟩ := a
  refine ⟨L*K,T ∩ u ⁻¹' S,inter_mem hT ((hk.continuousOn.continuousAt hT).preimage_mem_nhds hs),?_⟩
  exact hl.comp (hk.mono inter_subset_left) (fun _ h => h.2)

theorem Near.pair (a : Near p u) (b : Near p v) : Near p (fun q => (u q,v q)) := by
  obtain ⟨K,hK⟩ := a.pairs
  obtain ⟨L,hL⟩ := b.pairs
  apply near_of_pair (K := max K L)
  filter_upwards [hK,hL] with q hu hv
  rw [Prod.dist_eq,NNReal.coe_max,max_mul_of_nonneg _ _ dist_nonneg]
  exact max_le_max hu hv

theorem Near.smooth {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Point → X} {A : X → Y}
    (a : Near p f) (h : ContDiffAt ℝ 1 A (f p)) : Near p (fun q => A (f q)) := by
  obtain ⟨_,_,hs,hl⟩ := h.exists_lipschitzOnWith
  exact a.comp hs hl

theorem Near.mul {A B : Point → Mat} (a : Near p A) (b : Near p B) :
    Near p (fun q => A q * B q) := (a.pair b).smooth (cdMul _)

end CriticalAMO.Stability
