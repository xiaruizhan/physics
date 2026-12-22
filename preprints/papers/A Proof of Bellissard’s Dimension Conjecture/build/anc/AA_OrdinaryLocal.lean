module

public import AA_StabilitySample
public import AA_OrdinaryPassage
public import AA_OrientationOrdinary

/-! # A Lipschitz representative through every oriented ordinary passage -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open CriticalAMO.Orientation (params)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {p q : Point} {h : ℝ} {A : Family}

theorem Actual.oriented (a : Actual h p A) (hh : 0 < h) :
    ∃ q, Passage h p q ∧ Orientation.read (Orientation.samples h A) = params q := by
  obtain ⟨c,W,hw,rfl⟩ := a
  obtain ⟨E,s,t,X,het⟩ := ChartTransition.ordinary_standard p.phase_unit p.surface hh
    c.N (OrdinaryRigidity.framed hw) hw
  obtain ⟨q,hq⟩ := Orientation.ordinary (p := p) c hh.ne' hw het
  rw [normFrame_eq hw] at hq
  exact ⟨q,⟨c,W,E,s,t,X,hw,het,hq⟩,hq.readout⟩

theorem Passage.neighborhood (a : Passage h p q) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ f : Point → Point, f p = q ∧ (∃ K S, S ∈ 𝓝 p ∧ LipschitzOnWith K f S) ∧
      ∀ᶠ x in 𝓝 p, Passage h x (f x) := by
  classical
  obtain ⟨c,W,E,s,t,X,hw,_,ho⟩ := a
  have ha : Actual h p (c.D.F.lift W) := ⟨c,W,hw,rfl⟩
  obtain ⟨B,hB⟩ := ha.nearby hh hd
  have h₀ := hB.self_of_nhds.unique ha hh hd
  let : Nonempty Point := ⟨p⟩
  obtain ⟨f,hf⟩ := select (R := fun x y => Passage h x y ∧ Orientation.read (Orientation.samples h (B x)) = params y)
    (hB.mono fun _ h => h.oriented hh)
  refine ⟨f,params_injective ?_,?_,hf.mono fun _ h => h.1⟩
  · rw [← hf.self_of_nhds.2,h₀,ho.readout]
  have hs : ContDiffAt ℝ 1 Orientation.read (Orientation.samples h (B p)) := h₀.symm ▸ ho.smooth
  have hn := (ha.samples hh hd hB).smooth hs
  have hr : Near p (fun x => params (f x)) := hn.congr (hf.mono fun _ h => h.2)
  obtain ⟨K,S,hS,hK⟩ := hr
  exact ⟨K,S,hS,LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [← isom.dist_eq (f x) (f y)]
    exact hK.dist_le_mul x hx y hy⟩

end CriticalAMO.Stability
