module

public import AA_LabelLattice
public import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Tactic.Linarith

/-! # Joint gluing of positive labels on the plane (W4)
Subtract the linear drift before making the two periodizations.
The proof works over a noncompact parameter space, including h = 0. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice AddCommGroup

namespace Glue

def fold (a : ℝ) := toIcoMod (show (0:ℝ) < 1 by norm_num) a

theorem fold_mem {a b : ℝ} (hab : b = a+1) (x : ℝ) : fold a x ∈ Icc a b := by
  subst b
  exact Ico_subset_Icc_self (toIcoMod_mem_Ico _ _ _)

theorem fold_shift (a x : ℝ) : fold a (x+1) = fold a x := toIcoMod_add_right _ _ _

theorem fold_id {a b x : ℝ} {g : ℝ → ℝ} (hab : b = a+1) (hg : g a = g b)
    (hx : x ∈ Icc a b) : g (fold a x) = g x := by
  subst b
  rcases hx.2.eq_or_lt with e|e
  · rw [e,fold,toIcoMod_apply_right,hg]
  rw [fold,(toIcoMod_eq_self _).mpr ⟨hx.1,e⟩]

theorem joint {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : ℝ} {u : X → ℝ} {g : X → ℝ → ℝ} (hab : b = a+1)
    (hu : Continuous u)
    (hc : ContinuousOn (fun z : X × ℝ => g z.1 z.2) (s ×ˢ Icc a b))
    (he : ∀ p ∈ s, g p a = g p b) :
    ContinuousOn (fun p => g p (fold a (u p))) s := by
  subst b
  let hp := (show (0:ℝ) < 1 by norm_num)
  intro p hp'
  let L := s ∩ u ⁻¹' Iic (u p)
  let R := s ∩ u ⁻¹' Ici (u p)
  have hL : p ∈ L := ⟨hp',le_rfl⟩
  have hR : p ∈ R := ⟨hp',le_rfl⟩
  have hcover : s ⊆ L ∪ R := fun q hq => (le_total (u q) (u p)).imp
    (fun h => ⟨hq,h⟩) (fun h => ⟨hq,h⟩)
  refine ContinuousWithinAt.mono (ContinuousWithinAt.union ?_ ?_) hcover
  · let v := toIocMod hp a
    have hv : ContinuousWithinAt (v ∘ u) L p :=
      (continuousWithinAt_toIocMod_Iic hp a (u p)).comp hu.continuousWithinAt
        (fun _ h => h.2)
    have hmaps : MapsTo (fun q => (q, v (u q))) L (s ×ˢ Icc a (a+1)) :=
      fun _ h => ⟨h.1,Ioc_subset_Icc_self (toIocMod_mem_Ioc hp _ _)⟩
    have hc' : ContinuousWithinAt (fun q => g q (v (u q))) L p :=
      (hc _ (hmaps hL)).comp (f:=fun q => (q,v (u q))) (continuousWithinAt_id.prodMk hv) hmaps
    refine hc'.congr_of_mem ?_ hL
    intro q hq
    change g q (toIcoMod hp a (u q)) = g q (toIocMod hp a (u q))
    by_cases h : a ≡ u q [PMOD (1:ℝ)]
    · rw [(modEq_iff_toIcoMod_eq_left hp).mp h, (modEq_iff_toIocMod_eq_right hp).mp h]
      exact he _ hq.1
    rw [(not_modEq_iff_toIcoMod_eq_toIocMod hp).mp h]
  · have hv : ContinuousWithinAt (fold a ∘ u) R p :=
      (continuousWithinAt_toIcoMod_Ici hp a (u p)).comp hu.continuousWithinAt
        (fun _ h => h.2)
    have hmaps : MapsTo (fun q => (q, fold a (u q))) R (s ×ˢ Icc a (a+1)) :=
      fun _ h => ⟨h.1,fold_mem rfl _⟩
    exact (hc _ (hmaps hR)).comp (f:=fun q => (q,fold a (u q))) (continuousWithinAt_id.prodMk hv) hmaps

end Glue

open Glue

variable {f : ℝ → P → ℝ}

theorem glue_label
    (hc : ContinuousOn (fun z : ℝ × P => f z.1 z.2)
      (Ico (0:ℝ) 1 ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2))))
    (hx : ∀ h ∈ Ico (0:ℝ) 1, ∀ y ∈ Icc (-(1/2:ℝ)) (1/2), f h (1,y) = f h (0,y) + 1)
    (hy : ∀ h ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, f h (x,1/2) = f h (x,-(1/2)) + h)
    (hb : ∀ h ∈ Ico (0:ℝ) 1, ∀ p ∈ (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)), |f h p| ≤ 5/2)
    (h0 : ∀ h ∈ Ico (0:ℝ) 1, f h 0 = 0) :
    ∃ L : ℝ → P → ℝ, ContinuousOn (fun z : ℝ × P => L z.1 z.2) (Ico (0:ℝ) 1 ×ˢ univ) ∧
      ∀ h ∈ Ico (0:ℝ) 1, Shift (L h) h ∧ L h 0 = 0 ∧
        (∀ p ∈ (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)), L h p = f h p) ∧
        (∀ p : P, |L h p - p.1 - h*p.2| ≤ 4) := by
  let a : ℝ := -(1/2)
  have hax : (1:ℝ) = 0+1 := by norm_num
  have hay : (1/2:ℝ) = a+1 := by norm_num [a]
  let D := Ico (0:ℝ) 1
  let X := Icc (0:ℝ) 1
  let Y := Icc a (1/2)
  let S := D ×ˢ ((univ : Set ℝ) ×ˢ Y)
  let g (h : ℝ) (p : P) := f h p - p.1 - h*p.2
  have hgc : ContinuousOn (fun z : ℝ × P => g z.1 z.2) (D ×ˢ (X ×ˢ Y)) :=
    (hc.sub (by fun_prop)).sub (by fun_prop)
  have hgx (h : ℝ) (hh : h ∈ D) (y : ℝ) (hy' : y ∈ Y) : g h (0,y) = g h (1,y) := by
    simp [g,hx h hh y hy']
  have hgy (h : ℝ) (hh : h ∈ D) (x : ℝ) (hx' : x ∈ X) : g h (x,a) = g h (x,1/2) := by
    simp only [g,a,hy h hh x hx']
    ring
  let G (h : ℝ) (p : P) := g h (fold 0 p.1,p.2)
  have hGc : ContinuousOn (fun z : ℝ × P => G z.1 z.2) S := by
    refine joint (s:=S) (u := fun z : ℝ × P => z.2.1)
      (g := fun z t => g z.1 (t,z.2.2)) hax (by fun_prop) ?_
      (fun z hz => hgx z.1 hz.1 z.2.2 hz.2.2)
    exact hgc.comp (f:=fun z : (ℝ × P) × ℝ => (z.1.1,z.2,z.1.2.2)) (by fun_prop)
      (fun _ hz => ⟨hz.1.1,hz.2,hz.1.2.2⟩)
  let H (h : ℝ) (p : P) := G h (p.1,fold a p.2)
  have hHc : ContinuousOn (fun z : ℝ × P => H z.1 z.2) (D ×ˢ univ) := by
    refine joint (s:=D ×ˢ (univ : Set P)) (u := fun z : ℝ × P => z.2.2)
      (g := fun z t => G z.1 (z.2.1,t)) hay (by fun_prop) ?_
      (fun z hz => hgy z.1 hz.1 _ (fold_mem hax _))
    exact hGc.comp (f:=fun z : (ℝ × P) × ℝ => (z.1.1,z.1.2.1,z.2)) (by fun_prop)
      (fun _ hz => ⟨hz.1.1,mem_univ _,hz.2⟩)
  let L (h : ℝ) (p : P) := H h p + p.1 + h*p.2
  refine ⟨L,(hHc.add (by fun_prop)).add (by fun_prop), fun h hh => ?_⟩
  have he (p : P) (hp : p ∈ X ×ˢ Y) : L h p = f h p := by
    have hx' := fold_id (g := fun x => g h (x,fold a p.2)) hax
      (hgx h hh _ (fold_mem hay _)) hp.1
    have hy' := fold_id (g := fun y => g h (p.1,y)) hay (hgy h hh p.1 hp.1) hp.2
    change g h (fold 0 p.1,fold a p.2) + p.1 + h*p.2 = f h p
    rw [hx',hy']
    simp [g]
    ring
  refine ⟨shift_of_unit ?_ ?_,(he 0 ?_).trans (h0 h hh),he,?_⟩
  · intro x y
    simp only [L,H,G,fold_shift]
    ring
  · intro x y
    simp only [L,H,G,fold_shift]
    ring
  · change (0:ℝ) ∈ X ∧ (0:ℝ) ∈ Y
    norm_num [X,Y,a]
  intro p
  let q : P := (fold 0 p.1,fold a p.2)
  have hq : q ∈ X ×ˢ Y := ⟨fold_mem hax _,fold_mem hay _⟩
  have hqx : q.1 ∈ Icc (0:ℝ) 1 := hq.1
  have hqy : q.2 ∈ Icc (-(1/2:ℝ)) (1/2) := hq.2
  have hqy' : |h * q.2| ≤ 1/2 := by
    rw [abs_mul,abs_of_nonneg hh.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh.2.le).trans (abs_le.mpr hqy)
  change |g h q + p.1 + h*p.2 - p.1 - h*p.2| ≤ 4
  rw [abs_le]
  unfold g
  constructor <;> linarith only [hqx.1,hqx.2,(abs_le.mp hqy').1,(abs_le.mp hqy').2,
    (abs_le.mp (hb h hh q hq)).1,(abs_le.mp (hb h hh q hq)).2]

end CriticalAMO.Winding
