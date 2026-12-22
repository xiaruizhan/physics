module

public import AA_WindingPoint

/-! # The global law (W5) with countably many exceptional points

The omitted fibers need not be assigned any frames: adding their
label errors to a countable set costs nothing in the argument.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open LabelLattice RealWinding Set Function
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

/-- Local data for the positive labels L = -R, with compatible orientations. -/
def OrientedAt (h h' x y : ℝ) : Prop :=
  ∃ (M N : Loop) (α : ℝ) (B : ℝ → Mat), Frame h α M N B ∧ (B 0).det.re < 0 ∧
    Match h x (-(rotation M h)) ∧ Match h' y (-(rotation N h'))

/-- Alternative without any consistency of the two orientations. -/
def SignedAt (h h' x y : ℝ) : Prop :=
  ∃ (M N : Loop) (α : ℝ) (B : ℝ → Mat), Frame h α M N B ∧
    Either h x (rotation M h) ∧ Either h' y (rotation N h')

variable {F : P → P} {L M : P → ℝ} {h h' C K : ℝ} {d : ℤ} {S : Set P}

theorem countable_bias (hf : Continuous F) (hl : Continuous L) (hm : Continuous M)
    (hs : S.Countable) (ha : ∀ p ∉ S, Match h' (M (F p)) (L p / h)) (p : P) :
    M (F p) - L p / h = M (F 0) - L 0 / h := by
  let g := fun x => M (F x) - L x / h
  have hg : Continuous g := (hm.comp hf).sub (hl.div_const _)
  have hsub : g '' univ ⊆ range (weight h') ∪ g '' S := by
    rintro _ ⟨x,-,rfl⟩
    by_cases hx : x ∈ S
    · exact .inr (mem_image_of_mem _ hx)
    obtain ⟨j,hj⟩ := ha x hx
    exact .inl ⟨j,hj.symm⟩
  exact ((countable_range (weight h')).union (hs.image g)).isTotallyDisconnected _ hsub
    (isPreconnected_univ.image g hg.continuousOn)
    (mem_image_of_mem g (mem_univ p)) (mem_image_of_mem g (mem_univ 0))

theorem w5_oriented (hf : Continuous F) (hi : Injective F) (hd : Deck F)
    (hL : Shift L h) (hM : Shift M h') (hl : Continuous L) (hm : Continuous M)
    (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1) (hirr : Irrational h')
    (hs : S.Countable) (hp : ∀ p ∉ S, OrientedAt h h' (L p) (M (F p))) :
    (∀ p, M (F p) = L p / h + (M (F 0) - L 0 / h)) ∧
    ∀ p j, F (p + embed j) = F p + embed (step d j) := by
  have hu (p : P) : M (F p) = L p / h + (M (F 0) - L 0 / h) := by
    apply sub_eq_iff_eq_add'.mp
    apply countable_bias (h':=h') hf hl hm hs
    intro x hx
    obtain ⟨_,_,_,_,a,hb,hl',hm'⟩ := hp x hx
    exact a.positive_label hh ha ht hb hl' hm'
  exact ⟨hu,lattice_law hd hf hi hL hM hh.ne' ha hirr hu⟩

theorem w5_normalized (hf : Continuous F) (hi : Injective F) (hd : Deck F)
    (hL : Shift L h) (hM : Shift M h') (hl : Continuous L) (hm : Continuous M)
    (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1) (hirr : Irrational h')
    (hL₀ : L 0 = 0) (hM₀ : M (F 0) = 0)
    (hs : S.Countable) (hp : ∀ p ∉ S, OrientedAt h h' (L p) (M (F p))) :
    (∀ p, M (F p) = L p / h) ∧
    ∀ p j, F (p + embed j) = F p + embed (step d j) := by
  simpa [hL₀,hM₀] using w5_oriented hf hi hd hL hM hl hm hh ha ht hirr hs hp

end CriticalAMO.Winding
