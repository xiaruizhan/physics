module

public import AA_SampleLimit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Finite interpolation: holomorphic linear systems on arbitrary parameter domains -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open Matrix Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] {U : Set P}

theorem det_diff {A : P → Matrix ι ι ℂ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U) :
    DifferentiableOn ℂ (fun z => (A z).det) U := by
  simp only [det_apply']
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.const_mul
  suffices ∀ s : Finset ι, DifferentiableOn ℂ (fun z => ∏ i ∈ s, A z (σ i) i) U from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hd _ _).mul ih

theorem system {A : P → Matrix ι ι ℂ} {b : P → ι → ℂ}
    (hd : ∀ i j, DifferentiableOn ℂ (fun z => A z i j) U)
    (hb : ∀ i, DifferentiableOn ℂ (fun z => b z i) U)
    (hk : ∀ z ∈ U, ∀ t, (A z) *ᵥ t = 0 → t = 0) :
    ∃ t : P → ι → ℂ, (∀ i, DifferentiableOn ℂ (fun z => t z i) U) ∧
      ∀ z ∈ U, A z *ᵥ t z = b z := by
  have hn (z) (hz : z ∈ U) : (A z).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro x y h
    exact sub_eq_zero.mp (hk z hz (x-y) (by rw [mulVec_sub,h,sub_self]))
  refine ⟨fun z => (A z).det⁻¹ • (A z).cramer (b z),?_,?_⟩
  · intro i
    simp only [Pi.smul_apply,smul_eq_mul,cramer_apply]
    apply ((det_diff hd).inv hn).mul
    apply det_diff (A := fun z => (A z).updateCol i (b z))
    intro j k
    by_cases he : k = i
    · simpa only [updateCol_apply,ite_eq_left he] using hb j
    simpa only [updateCol_apply,ite_eq_right he] using hd j k
  intro z hz
  rw [mulVec_smul,mulVec_cramer,inv_smul_smul₀ (hn z hz)]

end CriticalAMO.Galerkin
