module

public import AA_PassageLocal
public import AA_PassageOffGrid
public import AA_ChartSection

/-! # Continuity and local injectivity off the grid

The section is only needed at the input chart. The output representative
itself need not be continuous, since the torus coordinates are rigid.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set Filter LabelLattice PlaneWind
open Winding.Decode (pos section_at)
open scoped Topology

variable {h : ℝ} {x : P} {F : P → P}

theorem local_of_passage
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j)))
    (hx : ∃ p q, translateEq (pos h p) x ∧ Passage h p q) :
    ContinuousAt (fun y => wrap (F y + F y)) x ∧
      ∃ s ∈ 𝓝 x, InjOn (fun y => wrap (F y + F y)) s :=
  local_of_section (fun _ => section_at (same_iff.mpr rfl)) hh hd ha hl hx

theorem local_off_grid
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j)))
    (hx : x ∉ range embed) :
    ContinuousAt (fun y => wrap (F y + F y)) x ∧
      ∃ s ∈ 𝓝 x, InjOn (fun y => wrap (F y + F y)) s :=
  local_of_passage hh hd ha hl (passage_off_grid hh hd hx)

end CriticalAMO.Stability
