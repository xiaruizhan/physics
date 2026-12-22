module

public import AA_OrientationSpec

/-! # Passing from a complex intertwiner to a real oriented one -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding ConePositive
open Monodromy (Point)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {U V : Mat} {M N : ℝ → Mat} {q : Point}

theorem inv_real (hr : IsReal U) (hn : U.det ≠ 0) : IsReal U⁻¹ := by
  have he : U.map (starRingEnd ℂ) = U := Matrix.ext hr
  have ha := congrArg (fun T : Mat => T.map (starRingEnd ℂ))
    (mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hn))
  rw [Matrix.map_mul,he,Matrix.map_one _ (map_zero _) (map_one _)] at ha
  exact IsReal.of_map (Matrix.inv_eq_right_inv ha).symm

theorem real_pencil (hn : U.det ≠ 0) (hm : ∀ x, IsReal (M x))
    (ho : ∀ x, IsReal (N x)) (hu : ∀ x, M x * U = U * N x) :
    ∃ V : Mat, IsReal V ∧ V.det ≠ 0 ∧ ∀ x, M x * V = V * N x := by
  let T := U.map (starRingEnd ℂ)
  let R := U + T
  let J := I • (U - T)
  have ht (x : ℝ) : M x * T = T * N x := by
    have ha := congrArg (fun A : Mat => A.map (starRingEnd ℂ)) (hu x)
    rw [Matrix.map_mul,Matrix.map_mul,show (M x).map (starRingEnd ℂ) = M x from Matrix.ext (hm x),
      show (N x).map (starRingEnd ℂ) = N x from Matrix.ext (ho x)] at ha
    exact ha
  have hr : IsReal R := by intro i j; simp [R,T,add_comm]
  have hj : IsReal J := by intro i j; simp [J,T]; ring
  have hx (x : ℝ) : M x * R = R * N x := by unfold R; rw [mul_add,hu,ht,← add_mul]
  have hy (x : ℝ) : M x * J = J * N x := by
    unfold J
    rw [mul_smul_comm,smul_mul_assoc,mul_sub,hu,ht,← sub_mul]
  by_cases h₁ : R.det = 0
  · by_cases h₂ : J.det = 0
    · refine ⟨R+J,fun i j => by simp [hr i j,hj i j],?_,fun x => ?_⟩
      · intro h₃
        have ha : R-I • J = (2:ℂ) • U := by
          rw [show J = I • (U-T) from rfl,smul_smul,Complex.I_mul_I,neg_one_smul,
            sub_neg_eq_add,two_smul]
          unfold R
          abel
        have hb : (R-I • J).det = 0 := by
          simp only [det_fin_two,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,
            smul_eq_mul] at h₁ h₂ h₃ ⊢
          linear_combination (1+I)*h₁ + (I^2+I)*h₂ - I*h₃
        rw [ha,Matrix.det_smul] at hb
        exact hn ((mul_eq_zero.mp hb).resolve_left (by norm_num))
      · rw [mul_add,hx,hy,← add_mul]
    exact ⟨J,hj,h₂,hy⟩
  exact ⟨R,hr,h₁,hx⟩

def reversePoint (q : Point) : Point :=
  ⟨q.e,-q.s,-q.k,by simp [q.phase_unit],by simpa [RealUpper.Surface] using q.surface⟩

theorem reverse_matrix (q : Point) (x : ℝ) :
    Chart.matrix q x * Recip.Z = Recip.Z * Chart.matrix (reversePoint q) x := by
  rw [Chart.matrix_eq,Chart.matrix_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Recip.Z,Chart.physical,reversePoint,r,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem negative_basis (hn : U.det ≠ 0) (hm : ∀ x, IsReal (M x))
    (hu : ∀ x, M x * U = U * Chart.matrix q x) :
    ∃ (q' : Point) (V : Mat), q'.e = q.e ∧ q'.s * (I*q'.k) = q.s * (I*q.k) ∧
       IsReal V ∧ V.det.re < 0 ∧ ∀ x, M x * V = V * Chart.matrix q' x := by
  obtain ⟨V,hr,hv,he⟩ := real_pencil hn hm (fun x => (Chart.matrix_direct q x).real) hu
  have h₀ : V.det.re ≠ 0 := fun h => hv (Complex.ext h hr.det_im)
  rcases h₀.lt_or_gt with h|h
  · exact ⟨q,V,rfl,rfl,hr,h,he⟩
  have hz : IsReal Recip.Z := by intro i j; fin_cases i <;> fin_cases j <;> simp [Recip.Z]
  refine ⟨reversePoint q,V*Recip.Z,rfl,by simp [reversePoint],hr.mul hz,?_,fun x => ?_⟩
  · rw [det_mul,show Recip.Z.det = -1 by simp [Recip.Z,det_fin_two],mul_neg_one,
      Complex.neg_re]
    exact neg_neg_of_pos h
  rw [← mul_assoc,he,mul_assoc,reverse_matrix,mul_assoc]

end CriticalAMO.Orientation
