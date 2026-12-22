module

public import AA_W1Surface
public import AA_WindingGraph
import Mathlib.Tactic.Abel

/-! # The finite chart orbit equals the signed integer orbit

When k = 0 the odd vertical translate is not in the finite chart.
Its exclusion follows from the open height range, not from an assumption
about chart representatives. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind
open Monodromy (Point)

variable {h : ℝ} {p q : Point} {x y z : P}

def equiv (x y : P) := ∃ j : Z, y = x + embed j ∨ y = -x + embed j

theorem equiv.symm (he : equiv x y) : equiv y x := by
  obtain ⟨j,hj|hj⟩ := he
  · exact ⟨-j,.inl (by rw [hj,show embed (-j) = -embed j by ext <;> simp [embed]]; abel)⟩
  exact ⟨j,.inr (by rw [hj]; abel)⟩

theorem equiv.trans (he : equiv x y) (hf : equiv y z) : equiv x z := by
  obtain ⟨j,hj⟩ := he
  obtain ⟨k,hk⟩ := hf
  have ha : embed (j+k) = embed j + embed k := by ext <;> simp [embed]
  have hb : embed (k-j) = embed k - embed j := by ext <;> simp [embed]
  rcases hj with hj|hj <;> rcases hk with hk|hk
  · exact ⟨j+k,.inl (by rw [hk,hj,ha]; abel)⟩
  · exact ⟨k-j,.inr (by rw [hk,hj,hb]; abel)⟩
  · exact ⟨j+k,.inr (by rw [hk,hj,ha]; abel)⟩
  exact ⟨k-j,.inl (by rw [hk,hj,hb]; abel)⟩

theorem equiv.of_same (he : same y x) : equiv x y := by
  obtain ⟨j,hj⟩ := he
  exact ⟨2*j,.inl hj⟩

theorem equiv.of_shift {j : Z} (he : same y (x + embed j)) : equiv x y :=
  (show equiv x (x + embed j) from ⟨j,.inl rfl⟩).trans (equiv.of_same he)

theorem turn_eq (h : ℝ) : RealWinding.Recip.turn h = Angle.phase (π*h) := by
  simp [RealWinding.Recip.turn,Angle.phase,Circle.coe_exp]

theorem orbit_forward (hc : ChartOrbit h p q) : equiv (pos h p) (pos h q) := by
  induction hc with
  | same he =>
    rcases (coord_iff h).mp he.symm with ha|hb
    · exact equiv.of_same ha
    obtain ⟨j,hj⟩ := hb
    exact ⟨2*j,.inr hj⟩
  | horizontal he hs hk => exact equiv.of_shift (pos_J he hs hk)
  | vertical hk hs hq =>
    rw [turn_eq] at hs
    exact equiv.of_shift (pos_reciprocal hk hs hq)
  | symm _ ih => exact ih.symm
  | trans _ _ ha hb => exact ha.trans hb

theorem orbit_J (h : ℝ) (p : Point) : ChartOrbit h p (J p) := .horizontal rfl rfl rfl

theorem orbit_D (h : ℝ) (hk : p.k ≠ 0) : ChartOrbit h p (D h p hk) := by
  refine .vertical hk ?_ rfl
  rw [turn_eq]
  rfl

theorem same_of_parity {x y : P} (a b : ℤ)
    (hx : x.1 = y.1 + 2*a) (hy : x.2 = y.2 + 2*b) : same x y :=
  ⟨(a,b),Prod.ext (by simpa [evenGrid,embed] using hx) (by simpa [evenGrid,embed] using hy)⟩

theorem orbit_shift_horizontal (a b : ℤ)
    (hx : (pos h q).1 = (pos h p).1 + a)
    (hy : (pos h q).2 = (pos h p).2 + 2*b) : ChartOrbit h p q := by
  by_cases ha : a % 2 = 0
  · have hq : q = p := pos_inj (h:=h) (same_of_parity (a/2) b
      (by rw [hx]; congr 1; exact_mod_cast (show a = 2*(a/2) by omega)) hy)
    rw [hq]
    exact ChartOrbit.refl _ _
  have hp : same (pos h q) (pos h p + embed (1,0)) := by
    refine same_of_parity (a/2) b ?_ ?_
    · have ha' : (a:ℝ) = 1 + 2*↑(a/2 : ℤ) := by
        exact_mod_cast (show a = 1 + 2*(a/2) by omega)
      simp only [Prod.fst_add,embed,Int.cast_one,hx,ha',add_assoc]
    simpa [embed] using hy
  have he : q = J p := pos_inj (h:=h) (same_iff.mpr
    ((same_iff.mp hp).trans (same_iff.mp (J_pos h p)).symm))
  rw [he]
  exact orbit_J _ _

theorem orbit_shift {j : Z} (he : pos h q = pos h p + embed j) : ChartOrbit h p q := by
  have hx : (pos h q).1 = (pos h p).1 + (j.1 : ℝ) := congrArg Prod.fst he
  have hy : (pos h q).2 = (pos h p).2 + (j.2 : ℝ) := congrArg Prod.snd he
  by_cases hj : j.2 % 2 = 0
  · apply orbit_shift_horizontal j.1 (j.2/2) hx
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
  refine (orbit_D h hk).trans (orbit_shift_horizontal (j.1-2*k.1) (j.2/2-k.2) ?_ ?_)
  · change (pos h q).1 = (pos h r).1 + _
    rw [hx,hr]
    simp [evenGrid,embed]
  change (pos h q).2 = (pos h r).2 + _
  rw [hy,hr,hj']
  simp [evenGrid,embed]
  ring

theorem orbit_iff : ChartOrbit h p q ↔ equiv (pos h p) (pos h q) := by
  refine ⟨orbit_forward,?_⟩
  rintro ⟨j,hj|hj⟩
  · exact orbit_shift hj
  obtain ⟨k,hk⟩ := pos_flip' h p
  apply (show ChartOrbit h p (flip p) from .same (flip_coord _).symm).trans
  apply orbit_shift (j:=j-2*k)
  rw [hj,hk,show embed (j-2*k) = embed j - evenGrid k by
    ext <;> simp [evenGrid,embed]]
  abel

theorem orbit_cell (h : ℝ) (p : Point) :
    ∃ x : P, ∃ hx : x ∈ cell, ChartOrbit h p (point h x hx) := by
  have hs (q : Point) (ho : ChartOrbit h p q) (hq : |q.k| ≤ 1) :
      ∃ x : P, ∃ hx : x ∈ cell, ChartOrbit h p (point h x hx) := by
    rcases cell_or_J h hq with hv|hv
    · exact ⟨_,hv,by rw [point_pos hv]; exact ho⟩
    exact ⟨_,hv,by rw [point_pos hv]; exact ho.trans (orbit_J h q)⟩
  rcases le_or_gt |p.k| 1 with hk|hk
  · exact hs p (.refl _ _) hk
  have hn := abs_pos.mp (zero_lt_one.trans hk)
  apply hs (D h p hn) (orbit_D h hn)
  change |-p.k⁻¹| ≤ 1
  rw [abs_neg,abs_inv]
  exact inv_le_one_of_one_le₀ hk.le

theorem equiv.height_lift {x : P} (ha : equiv (pos h p) x) (hk : |p.k| ≤ 1) :
    ∃ j : ℤ, |x.2-j| ≤ 1/2 ∧ |coupling (x.2-j)| = |p.k| := by
  obtain ⟨j,rfl|rfl⟩ := ha
  · refine ⟨j.2,?_⟩
    change |height p.k + j.2 - j.2| ≤ 1/2 ∧
      |coupling (height p.k + j.2 - j.2)| = |p.k|
    rw [add_sub_cancel_right,coupling_height]
    exact ⟨height_small hk,rfl⟩
  refine ⟨j.2,?_⟩
  change |-height p.k + j.2 - j.2| ≤ 1/2 ∧
    |coupling (-height p.k + j.2 - j.2)| = |p.k|
  rw [add_sub_cancel_right,abs_neg,coupling_neg,coupling_height,abs_neg]
  exact ⟨height_small hk,rfl⟩

end CriticalAMO.Winding.Decode
