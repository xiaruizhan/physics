module

public import AA_PassageGrid
public import AA_WindingPlane

/-! # The oriented atlas covers precisely the complement of the integer grid -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set LabelLattice PlaneWind Monodromy

namespace Winding.Decode

theorem pos_off_grid (h : ℝ) (p : Point) : pos h p ∉ range embed := by
  rintro ⟨j,hj⟩
  obtain ⟨z,hz,ho⟩ := orbit_cell h p
  obtain ⟨i,hi|hi⟩ := orbit_forward ho
  · rw [pos_point,← hj] at hi
    exact not_lattice hz (j+i) (by rw [hi]; ext <;> simp [embed])
  rw [pos_point,← hj] at hi
  exact not_lattice hz (-j+i) (by rw [hi]; ext <;> simp [embed])

end Winding.Decode

namespace Stability
open Winding.Decode (pos pos_point J_pos)

variable {h : ℝ} {x : P}

theorem passage_off_grid (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hx : x ∉ range embed) :
    ∃ p q, translateEq (pos h p) x ∧ Passage h p q := by
  obtain ⟨z,hz,j,hj⟩ := Winding.finite_cell (p:=x) (fun k he => hx ⟨k,he.symm⟩)
  have hp : translateEq (pos h (Winding.point h z hz)) x := ⟨j,by rwa [pos_point]⟩
  obtain ⟨q,hq|hq⟩ := passage_cover hh hd (Winding.point h z hz)
  · exact ⟨_,q,hp,hq⟩
  exact ⟨_,q,(translateEq.of_shift (J_pos h _)).symm.trans hp,hq⟩

end Stability
end CriticalAMO
