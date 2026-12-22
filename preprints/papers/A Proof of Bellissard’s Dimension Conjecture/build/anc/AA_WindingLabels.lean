module

public import AA_LabelLattice
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The projective label ambiguity in W5 -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open LabelLattice Set Function
open scoped Real

/-- Difference in ℤ+hℤ, with *no* sign ambiguity. -/
def Match (h x y : ℝ) : Prop := ∃ j : Z, x - y = weight h j

/-- The local choice of real coordinates may reverse both angles. -/
def Either (h x y : ℝ) : Prop := Match h x y ∨ Match h x (-y)

variable {h h' x y z U V : ℝ} {N a b : ℤ}

theorem Match.refl (h x : ℝ) : Match h x x := ⟨0,by simp [weight]⟩

theorem Match.symm (a : Match h x y) : Match h y x := by
  obtain ⟨j,hj⟩ := a
  refine ⟨-j,?_⟩
  simp [weight] at hj ⊢
  linarith

theorem Match.trans (a : Match h x y) (b : Match h y z) : Match h x z := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i+j,?_⟩
  simp [weight] at hi hj ⊢
  linarith

theorem Match.neg (a : Match h x y) : Match h (-x) (-y) := by
  obtain ⟨j,hj⟩ := a
  refine ⟨-j,?_⟩
  simp [weight] at hj ⊢
  linarith

theorem Match.scale (a : Match h x y) (hh : 0 < h) (hd : h⁻¹ = N + h') :
    Match h' (x/h) (y/h) := by
  obtain ⟨j,hj⟩ := a
  exact ⟨step N j,by rw [← sub_div,hj,weight_step hh.ne' hd]⟩

theorem Either.symm (a : Either h x y) : Either h y x := by
  rcases a with a|a
  · exact .inl a.symm
  exact .inr (by simpa using a.symm.neg)

theorem Either.trans (a : Either h x y) (b : Either h y z) : Either h x z := by
  rcases a with a|a <;> rcases b with b|b
  · exact .inl (a.trans b)
  · exact .inr (a.trans b)
  · exact .inr (a.trans b.neg)
  exact .inl (by simpa using a.trans b.neg)

theorem Either.scale (a : Either h x y) (hh : 0 < h) (hd : h⁻¹ = N + h') :
    Either h' (x/h) (y/h) := by
  rcases a with a|a
  · exact .inl (a.scale hh hd)
  exact .inr (by simpa [neg_div] using a.scale hh hd)

theorem rotation_match (hh : 0 < h) (hd : h⁻¹ = N + h')
    (hu : U + a*π = h * (V + b*π)) : Match h' (V/π) (U/π/h) := by
  have ht : V/π - U/π/h = (a:ℝ)/h - b := by
    field_simp
    linarith
  refine ⟨(N*a-b,a),?_⟩
  rw [ht,div_eq_mul_inv,hd]
  simp only [weight,Int.cast_sub,Int.cast_mul]
  ring

variable {F : P → P} {L M : P → ℝ}

/-- A continuous label error in the same countable group is constant.
This argument does not require the group to be discrete. -/
theorem constant_bias (hf : Continuous F) (hl : Continuous L) (hm : Continuous M)
    (ha : ∀ p, Match h' (M (F p)) (L p / h)) (p : P) :
    M (F p) - L p / h = M (F 0) - L 0 / h := by
  let g := fun x => M (F x) - L x / h
  have hg : Continuous g := (hm.comp hf).sub (hl.div_const _)
  have hs : g '' univ ⊆ range (weight h') := by
    rintro _ ⟨x,-,rfl⟩
    obtain ⟨j,hj⟩ := ha x
    exact ⟨j,hj.symm⟩
  exact (countable_range (weight h')).isTotallyDisconnected _ hs
    (isPreconnected_univ.image g hg.continuousOn)
    (mem_image_of_mem g (mem_univ p)) (mem_image_of_mem g (mem_univ 0))

/-- W5 with a consistent local orientation. No horizontal monotonicity
or prior selection of a common deck translation is needed. -/
theorem lattice_oriented (hf : Continuous F) (hi : Injective F) (hd : Deck F)
    (hL : Shift L h) (hM : Shift M h') (hl : Continuous L) (hm : Continuous M)
    (hh : 0 < h) (ha : h⁻¹ = N + h') (hirr : Irrational h')
    (hp : ∀ p, Match h' (M (F p)) (L p / h)) :
    (∀ p, M (F p) = L p / h + (M (F 0) - L 0 / h)) ∧
    ∀ p j, F (p + embed j) = F p + embed (step N j) := by
  have hu (p : P) := sub_eq_iff_eq_add'.mp (constant_bias hf hl hm hp p)
  exact ⟨hu,lattice_law hd hf hi hL hM hh.ne' ha hirr hu⟩

theorem lattice_normalized (hf : Continuous F) (hi : Injective F) (hd : Deck F)
    (hL : Shift L h) (hM : Shift M h') (hl : Continuous L) (hm : Continuous M)
    (hh : 0 < h) (ha : h⁻¹ = N + h') (hirr : Irrational h')
    (hL₀ : L 0 = 0) (hM₀ : M (F 0) = 0)
    (hp : ∀ p, Match h' (M (F p)) (L p / h)) :
    (∀ p, M (F p) = L p / h) ∧
    ∀ p j, F (p + embed j) = F p + embed (step N j) := by
  simpa [hL₀,hM₀] using lattice_oriented hf hi hd hL hM hl hm hh ha hirr hp

end CriticalAMO.Winding
