module

public import AA_ChartOutputUnique

/-! # Every complementary frame is a constant basis change of the switch

On the overlap, each column has exactly the two coefficients of U44.
The two independent columns assemble into the matrix L of U45, followed
by a single constant complex matrix. No reality of this matrix is needed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ChartTransition
open Matrix SmoothCylinder
open Tangent (Mat)
open CriticalAMO.Frame (transfer recover)
open Monodromy.ChartChoice (read_right positive_parameter)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

variable {h E E' : ℝ} {s t s' t' : ℂ} {X : Mat} {W A M : ℂ → Mat}
  {F : SmoothCylinder.Frame h M}

theorem half_basis (hA : ∀ j, HalfSection t (fun τ => (A τ).col j)) :
    ∃ K : Mat, ∀ τ, τ ≠ 0 → A τ = L t τ * K := by
  choose u v hu hv he using fun j => section_iff.mp (hA j)
  refine ⟨!![u 0 1,u 1 1;v 0 1,v 1 1],fun τ hτ => ?_⟩
  have hp (j) : v j 0 = -(t * v j 1) := eq_neg_of_add_eq_zero_left ((kernel_p _ _).mp (hv j))
  have hq (j) : u j 0 = 0 := (kernel_q _ _).mp (hu j)
  ext i j
  have hx : A τ i j = _ := congrFun (he j τ hτ) i
  rw [hx]
  fin_cases i <;> fin_cases j <;>
    simp [L,Matrix.mul_apply,Fin.sum_univ_two,hp,hq] <;> ring

namespace Standard
variable (p : Standard F W E s t X) (hh : h ≠ 0) (a : Complement F A)
include p hh a

theorem half_factor :
    ∃ K : Mat, ∀ z, A z = inBasis F W X z * L t (half h z) * K := by
  let B := inBasis F W X
  let S (τ : ℂ) := τ⁻¹ • descend h (relative B A) (τ^2)
  have hs (j) : HalfSection t (fun τ => (S τ).col j) :=
    (chartSection_iff p.top p.bottom).mp (p.descended_section hh a j)
  obtain ⟨K,hK⟩ := half_basis hs
  refine ⟨K,fun z => ?_⟩
  have he := hK _ (half_ne h z)
  unfold S B at he
  rw [half_sq,p.descended hh a,inv_smul_smul₀ (half_ne h z)] at he
  rw [mul_assoc,← he,relative,← mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (p.inv_basis z)),one_mul]

theorem switch_factor :
    ∃ K : Mat, K.det ≠ 0 ∧ ∀ z, A z = switch h s t (inBasis F W X) z * K := by
  obtain ⟨U,hu⟩ := p.half_factor hh a
  let C := J (half h 1) s t
  have hc : IsUnit C.det := by
    simp only [C,isUnit_iff_ne_zero,det_J]
    exact div_ne_zero (neg_ne_zero.mpr p.unit_ne) (pow_ne_zero 2 (half_ne h 1))
  have he (z : ℂ) : A z = switch h s t (inBasis F W X) z * (C⁻¹ * U) := by
    rw [hu,switch,D]
    simp only [C,mul_assoc,← mul_assoc (J _ _ _) (J _ _ _)⁻¹,
      mul_nonsing_inv _ hc,one_mul]
  refine ⟨C⁻¹ * U,?_,he⟩
  have hd := a.det 0
  rw [he,det_mul] at hd
  exact right_ne_zero_of_mul hd

/-- A new representative on the complementary chart is determined by
its shifted right multiplier, even when it is not given by the switch. -/
theorem reciprocal (ht' : conj t' = -t')
    (ha : ∀ z, A (z+1) = A z * (transfer E' s' t' (project h z / half h 1))ᵀ) :
    (s*t)*(s'*t') = half h 1 := by
  have hn := p.parameter_ne hh a
  obtain ⟨K,hK,he⟩ := p.switch_factor hh a
  obtain ⟨-,-,hi,-,ho⟩ := p.complementary hh (right_ne_zero_of_mul hn)
  have hu := read_right (J := 1) (B := A) (L := K) hi
    (fun z => (one_mul _).trans (he z)) ho ha
  have hk : IsUnit Kᵀ.det := by simp [hK]
  let H := half h 1
  obtain ⟨-,hb⟩ := recover (e := E') (s := s') (e' := nextE H s t)
      (s' := nextS H s) (t' := nextT t)
      (positive_parameter ht') (nonsing_inv_mul _ hk) (mul_nonsing_inv _ hk) (by
    intro ξ hξ
    have hn' := mul_ne_zero hξ (half_ne h 1)
    simpa only [H,transpose_mul,transpose_transpose,project_sheet hh hn' hn',
      mul_div_cancel_right₀ _ (half_ne h 1)]
      using congrArg Matrix.transpose (hu (sheet h (ξ*half h 1) (ξ*half h 1))).symm)
  rw [hb,next_parameter,mul_div_cancel₀ _ hn]

end Standard
end CriticalAMO.ChartTransition
