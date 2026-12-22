module

public import AA_W1Orbit
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Small-height representatives differ only by sign changes in energy and coupling -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open LabelLattice PlaneWind
open Monodromy (Point)

variable {h : ℝ} {p q : Point}

private theorem horizontal_abs {j : Z} (he : pos h q = pos h p + embed j)
    (hp : |(pos h p).2| < 3/4) (hq : |(pos h q).2| < 1/4) :
    |q.e| = |p.e| ∧ |q.k| = |p.k| := by
  have hx : (pos h q).1 = (pos h p).1 + (j.1 : ℝ) := congrArg Prod.fst he
  have hy : (pos h q).2 = (pos h p).2 + (j.2 : ℝ) := congrArg Prod.snd he
  have hj : |(j.2:ℝ)| < 1 :=
    abs_lt.mpr (by constructor <;> linarith [abs_lt.mp hp,abs_lt.mp hq])
  have hz : j.2 = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hj)
  rw [hz,Int.cast_zero,add_zero] at hy
  by_cases ha : j.1 % 2 = 0
  · have h : q = p := pos_inj (h:=h) (same_of_parity (j.1/2) 0
      (by rw [hx]; congr 1; exact_mod_cast (show j.1 = 2*(j.1/2) by omega)) (by simpa using hy))
    simp [h]
  have hm : same (pos h q) (pos h p + embed (1,0)) := by
    refine same_of_parity (j.1/2) 0 ?_ ?_
    · have ha' : (j.1:ℝ) = 1 + 2*↑(j.1/2 : ℤ) := by
        exact_mod_cast (show j.1 = 1 + 2*(j.1/2) by omega)
      simp only [Prod.fst_add,embed,Int.cast_one,hx,ha',add_assoc]
    simpa [embed] using hy
  have h : q = J p := pos_inj (h:=h) (same_iff.mpr
    ((same_iff.mp hm).trans (same_iff.mp (J_pos h p)).symm))
  simp [h,J]

theorem equiv.small_abs (he : equiv (pos h p) (pos h q))
    (hp : |(pos h p).2| < 3/4) (hq : |(pos h q).2| < 1/4) :
    |q.e| = |p.e| ∧ |q.k| = |p.k| := by
  obtain ⟨j,hj|hj⟩ := he
  · exact horizontal_abs hj hp hq
  obtain ⟨k,hk⟩ := pos_flip' h p
  have hm : pos h q = pos h (flip p) + embed (j-2*k) := by
    rw [hj,hk,show embed (j-2*k) = embed j - evenGrid k by
      ext <;> simp [evenGrid,embed]]
    abel
  have hp' : |(pos h (flip p)).2| < 3/4 := by
    change |height (-p.k)| < 3/4
    rw [height_neg,abs_neg]
    exact hp
  simpa only [flip,abs_neg] using horizontal_abs hm hp' hq


end CriticalAMO.Winding.Decode
