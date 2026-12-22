module

public import AA_PassageD
public import AA_OrientationJ
public import AA_PassageFlip
import Mathlib.Tactic.Abel

/-! # Descent to the oriented torus

Integer translates have four possible signed representatives. A vertical
odd shift requires nonzero input coupling; an ordinary pair across the
horizontal shift forces nonzero output coupling. No reflection is used.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open LabelLattice

namespace PlaneWind

def translateEq (x y : P) : Prop := ∃ j : Z, y = x + embed j

variable {x y z : P}

theorem translateEq.refl (x : P) : translateEq x x := ⟨0,by simp [embed]⟩

theorem translateEq.symm (he : translateEq x y) : translateEq y x := by
  obtain ⟨j,rfl⟩ := he
  exact ⟨-j,by rw [show embed (-j) = -embed j by ext <;> simp [embed]]; abel⟩

theorem translateEq.trans (he : translateEq x y) (hf : translateEq y z) : translateEq x z := by
  obtain ⟨j,rfl⟩ := he
  obtain ⟨k,rfl⟩ := hf
  exact ⟨j+k,by rw [show embed (j+k) = embed j + embed k by ext <;> simp [embed],add_assoc]⟩

theorem translateEq.of_same (he : same y x) : translateEq x y := by
  obtain ⟨j,hj⟩ := he
  exact ⟨2*j,hj⟩

theorem translateEq.of_shift {j : Z} (he : same y (x + embed j)) : translateEq x y :=
  (show translateEq x (x + embed j) from ⟨j,rfl⟩).trans (.of_same he)

end PlaneWind

open Monodromy (Point)
namespace Winding.Decode
open PlaneWind

variable {h : ℝ} {p q : Point}

private theorem normal_horizontal (a b : ℤ)
    (hx : (pos h q).1 = (pos h p).1 + a)
    (hy : (pos h q).2 = (pos h p).2 + 2*b) : q = p ∨ q = J p := by
  by_cases ha : a % 2 = 0
  · have hq : q = p := pos_inj (h:=h) (same_of_parity (a/2) b
      (by rw [hx]; congr 1; exact_mod_cast (show a = 2*(a/2) by omega)) hy)
    exact .inl hq
  have hp : same (pos h q) (pos h p + embed (1,0)) := by
    refine same_of_parity (a/2) b ?_ ?_
    · have ha' : (a:ℝ) = 1 + 2*↑(a/2 : ℤ) := by
        exact_mod_cast (show a = 1 + 2*(a/2) by omega)
      simp only [Prod.fst_add,embed,Int.cast_one,hx,ha',add_assoc]
    simpa [embed] using hy
  have he : q = J p := pos_inj (h:=h) (same_iff.mpr
    ((same_iff.mp hp).trans (same_iff.mp (J_pos h p)).symm))
  exact .inr he

theorem translate_cases (he : translateEq (pos h p) (pos h q)) :
    q = p ∨ q = J p ∨ ∃ hk : p.k ≠ 0, q = D h p hk ∨ q = J (D h p hk) := by
  obtain ⟨j,he⟩ := he
  have hx : (pos h q).1 = (pos h p).1 + (j.1 : ℝ) := congrArg Prod.fst he
  have hy : (pos h q).2 = (pos h p).2 + (j.2 : ℝ) := congrArg Prod.snd he
  by_cases hj : j.2 % 2 = 0
  · refine Or.imp id Or.inl (normal_horizontal j.1 (j.2/2) hx ?_)
    rw [hy]
    congr 1
    exact_mod_cast (show j.2 = 2*(j.2/2) by omega)
  have hk : p.k ≠ 0 := by
    intro hk
    change height q.k = height p.k + (j.2:ℝ) at hy
    rw [hk,height_zero,zero_add] at hy
    have hi := height_mem q.k
    rw [hy] at hi
    have ht : (-1:ℤ) < j.2 ∧ j.2 < 1 := by exact_mod_cast (show
      (-1:ℝ) < j.2 ∧ (j.2:ℝ) < 1 from hi)
    omega
  let r := D h p hk
  obtain ⟨k,hk'⟩ := D_pos h hk
  have hr : pos h r = pos h p + embed (0,1) + evenGrid k := hk'
  have hj' : (j.2:ℝ) = 1+2*↑(j.2/2:ℤ) := by
    exact_mod_cast (show j.2 = 1+2*(j.2/2) by omega)
  refine .inr (.inr ⟨hk,normal_horizontal (h:=h) (j.1-2*k.1) (j.2/2-k.2) ?_ ?_⟩)
  · change (pos h q).1 = (pos h r).1 + _
    rw [hx,hr]
    simp [evenGrid,embed]
  change (pos h q).2 = (pos h r).2 + _
  rw [hy,hr,hj']
  simp [evenGrid,embed]
  ring


end Winding.Decode

namespace Stability
open Winding.Decode (J D pos translate_cases J_pos)
open PlaneWind

variable {h : ℝ} {p p' q q' : Point}

theorem Passage.oriented_J (a : Passage h p q) (b : Passage h (J p) q')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ hk : q.k ≠ 0, q' = D h⁻¹ q hk := by
  obtain ⟨c,W,_,_,_,_,hw,hs,ho⟩ := a
  obtain ⟨d,V,_,_,_,_,hv,_,ho'⟩ := b
  rw [← normFrame_eq hw] at ho
  rw [← normFrame_eq hv] at ho'
  exact Orientation.oriented_J c d hh hd hw hv hs ho ho'

theorem Passage.shift_J (a : Passage h p q) (b : Passage h (J p) q')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    same (pos (Gauss.step h) q') (pos (Gauss.step h) q + embed (Gauss.digit h,1)) := by
  obtain ⟨hk,rfl⟩ := a.oriented_J b hh hd
  exact Orientation.D_tail h q hk

theorem Passage.translateEq (a : Passage h p q) (b : Passage h p' q')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hp : PlaneWind.translateEq (pos h p) (pos h p')) :
    PlaneWind.translateEq (pos (Gauss.step h) q) (pos (Gauss.step h) q') := by
  rcases translate_cases hp with rfl|rfl|⟨hk,rfl|rfl⟩
  · rw [a.unique b hh hd]
    exact .refl _
  · exact .of_shift (a.shift_J b hh hd)
  · rw [a.oriented_D hk b hh hd]
    exact .of_shift (J_pos _ _)
  exact (PlaneWind.translateEq.of_shift (J_pos _ q)).trans
    (.of_shift ((a.reciprocal hk hh hd).shift_J b hh hd))

end Stability
end CriticalAMO
