module

public import AA_PassageLift
public import AA_PassageOffGrid

/-! # A single oriented torus value from arbitrary local representatives -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set LabelLattice PlaneWind
open Winding.Decode (pos pos_off_grid pos_flip')

variable {h : ℝ}

theorem choice_grid (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ f : P → P, f 0 = 0 ∧ (∀ x, x ∈ range embed ↔ f x ∈ range embed) ∧
      (∀ x, translateEq (-(f x)) (f (-x))) ∧
      (∀ x j, translateEq (f x) (f (x+embed j))) ∧
      (∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (f (pos h p))) := by
  have h0 : (0:P) ∈ range embed := ⟨0,by simp [embed]⟩
  have pick (x : P) : ∃ y : P, (x ∈ range embed → y = 0) ∧
      (x ∉ range embed → ∃ p q, translateEq (pos h p) x ∧ Passage h p q ∧
        y = pos (Gauss.step h) q) := by
    by_cases hx : x ∈ range embed
    · exact ⟨0,fun _ => rfl,fun hn => (hn hx).elim⟩
    obtain ⟨p,q,hp,hq⟩ := passage_off_grid hh hd hx
    exact ⟨_,fun ht => (hx ht).elim,fun _ => ⟨p,q,hp,hq,rfl⟩⟩
  choose f hf using pick
  have hf' (x y : P) (he : translateEq x y) : translateEq (f x) (f y) := by
    by_cases hx : x ∈ range embed
    · rw [(hf x).1 hx,(hf y).1 (he.mem_grid hx)]
      exact .refl _
    obtain ⟨p,q,hp,hq,h⟩ := (hf x).2 hx
    obtain ⟨p',q',hp',hq',h'⟩ := (hf y).2 (mt he.symm.mem_grid hx)
    rw [h,h']
    exact hq.translateEq hq' hh hd ((hp.trans he).trans hp'.symm)
  refine ⟨f,(hf _).1 h0,?_,?_,fun x j => hf' _ _ ⟨j,rfl⟩,?_⟩
  · intro x
    constructor
    · intro hx
      rwa [(hf x).1 hx]
    intro ht
    by_contra hx
    obtain ⟨_,q,_,_,he⟩ := (hf x).2 hx
    rw [he] at ht
    exact pos_off_grid _ q ht
  · intro x
    have hn : x ∈ range embed ↔ -x ∈ range embed := by
      constructor
      · rintro ⟨j,rfl⟩
        exact ⟨-j,by ext <;> simp [embed]⟩
      rintro ⟨j,hj⟩
      exact ⟨-j,by rw [show embed (-j) = -embed j by ext <;> simp [embed],hj,neg_neg]⟩
    by_cases hx : x ∈ range embed
    · rw [(hf x).1 hx,(hf (-x)).1 (hn.mp hx),neg_zero]
      exact .refl _
    obtain ⟨p,q,hp,hq,he⟩ := (hf x).2 hx
    obtain ⟨p',q',hp',hq',he'⟩ := (hf (-x)).2 (mt hn.mpr hx)
    rw [he,he']
    have hflip := translateEq.of_same (pos_flip' h p)
    exact (translateEq.of_same (pos_flip' (Gauss.step h) q)).trans
      ((hq.flip hh hd).translateEq hq' hh hd ((hflip.symm.trans hp.neg).trans hp'.symm))
  intro p q hq
  obtain ⟨p',q',hp',hq',he⟩ := (hf _).2 (pos_off_grid h p)
  rw [he]
  exact hq.translateEq hq' hh hd hp'.symm

end CriticalAMO.Stability
