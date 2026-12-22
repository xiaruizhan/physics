module

public import AA_AntiRigidity

/-! # An ordinary chart and the missing Harper line (Frame §4)

A point is recorded in the first chart whenever possible. Only if
that chart fails do we record the energy on the complementary Harper
line. Both witnesses remain attached to the original construction.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open RealUpper SmoothCylinder
open ChartTransition (Standard Complement surface)
open CriticalAMO.Frame (Framed)
open Complex (I)
open scoped Matrix.Norms.Elementwise

abbrev ChartPoint := (ℂ × ℝ) ⊕ ℝ

variable {h e k e' k' : ℝ} {s s' : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'} {q : ChartPoint}

namespace Construction

def Hits (c : Construction h e s k) : ChartPoint → Prop
  | .inl p => ∃ W E u t X, c.IsOrdinary W ∧ Standard c.D.F W E u t X ∧ (u*t,E) = p
  | .inr E => ¬ Framed c.D.atlas ∧ ∃ A D, Complement c.D.F A ∧
      AntiSolution h (realTransfer e s k) A E D

theorem hits_exists (c : Construction h e s k) (hs : ‖s‖ = 1)
    (he : Surface e s k) (hh : 0 < h) : ∃ q, c.Hits q := by
  by_cases hf : Framed c.D.atlas
  · obtain ⟨W,hw⟩ := SmoothCylinder.Frame.ordinary_exists (F := c.D.F)
      (r := c.D.δ/2) (R := 2*c.D.δ⁻¹) hf
    obtain ⟨E,u,t,X,hX⟩ := ChartTransition.ordinary_standard hs he hh c.N hf hw
    exact ⟨.inl (u*t,E),W,E,u,t,X,hw,hX,rfl⟩
  · obtain ⟨A,E,D,ha,hu⟩ := ChartTransition.nontrivial_complement c.N hf
    exact ⟨.inr E,hf,A,D,ha,hu⟩

theorem Hits.surface {p : ℂ × ℝ} (hc : c.Hits (.inl p)) : surface p := by
  obtain ⟨_,_,_,_,_,_,u,rfl⟩ := hc
  exact u.parameter

/-- The two inputs and their choices of sealed frames may be entirely
independent. It is enough that the recorded output point agrees. -/
theorem Hits.input_unique (hc : c.Hits q) (hd : d.Hits q) (hh : 0 < h) :
    (s*(I*k),e) = (s'*(I*k'),e') := by
  cases q with
  | inl p =>
    obtain ⟨W,E,u,t,X,hw,hx,he⟩ := hc
    obtain ⟨V,E',u',t',Y,hv,hy,hf⟩ := hd
    exact OrdinaryRigidity.standard_unique hh hw hv hx hy (he.trans hf.symm)
  | inr E =>
    obtain ⟨-,A,D,ha,hu⟩ := hc
    obtain ⟨-,B,D',hb,hv⟩ := hd
    exact AntiRigidity.unique hh ha hb hu hv

end Construction

/-- The finite input in intrinsic coordinates; no choice of germ,
smooth seam, ordinary basis or representative is built into the graph. -/
def ChartGraph (h : ℝ) (p : ℂ × ℝ) (q : ChartPoint) : Prop :=
  ∃ (e : ℝ) (s : ℂ) (k : ℝ) (c : Construction h e s k), ‖s‖ = 1 ∧
    Surface e s k ∧ (k = 0 → s = -1) ∧ (s*(I*k),e) = p ∧ c.Hits q

namespace ChartGraph

theorem exists_of_parameters (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hs : ‖s‖ = 1) (he : Surface e s k) (h₀ : k = 0 → s = -1) :
    ∃ q, ChartGraph h (s*(I*k),e) q := by
  obtain ⟨c⟩ := construct hs he hh hd
  obtain ⟨q,hq⟩ := c.hits_exists hs he hh
  exact ⟨q,e,s,k,c,hs,he,h₀,rfl,hq⟩

theorem input_unique {p p' : ℂ × ℝ} (hp : ChartGraph h p q) (hp' : ChartGraph h p' q)
    (hh : 0 < h) : p = p' := by
  obtain ⟨_,_,_,_,_,_,_,rfl,hc⟩ := hp
  obtain ⟨_,_,_,_,_,_,_,rfl,hd⟩ := hp'
  exact hc.input_unique hd hh

end ChartGraph
end CriticalAMO.Monodromy
