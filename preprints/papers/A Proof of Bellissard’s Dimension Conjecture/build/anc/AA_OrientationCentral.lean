module

public import AA_OrientationMatch

/-! # Uniqueness of the complex change to a fixed real signed output -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding ConePositive
open Tangent (Mat)
open Monodromy (Point)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {p q : Point} {T V : Mat}

theorem central (q : Point) (ht : ∀ x : ℝ, Chart.matrix q x * T = T * Chart.matrix q x) :
    ∃ a : ℂ, T = a • (1:Mat) := by
  have hx : X (physicalSamples q) * T = T * X (physicalSamples q) := by
    simp only [X,physicalSamples,sub_mul,mul_sub,ht]
  rw [physical_X] at hx
  have hr : (r q.k:ℂ) ≠ 0 := by exact_mod_cast (r_pos _).ne'
  have h₁ : T 0 1 = 0 := by
    have hh := congrArg (fun A : Mat => A 0 1) hx
    simp [Matrix.mul_apply,Fin.sum_univ_two] at hh
    apply mul_left_cancel₀ hr
    linear_combination -hh/4
  have h₂ : T 1 0 = 0 := by
    have hh := congrArg (fun A : Mat => A 1 0) hx
    simp [Matrix.mul_apply,Fin.sum_univ_two] at hh
    apply mul_left_cancel₀ hr
    linear_combination hh/4
  have h₃ : T 0 0 = T 1 1 := by
    by_cases hk : q.k = 0
    · have hs : q.s = 1 ∨ q.s = -1 := by
        have hh := q.surface
        simp [RealUpper.Surface,hk] at hh
        exact sq_eq_one_iff.mp (by linear_combination hh)
      have he : (q.s.re:ℂ) ≠ 0 := by rcases hs with h|h <;> simp [h]
      have ht₀ : (physicalSamples q).1*T = T*(physicalSamples q).1 := ht 0
      rw [zero_q] at ht₀
      have hh := congrArg (fun A : Mat => A 0 1) ht₀
      simp [Chart.physical,Matrix.mul_apply,Fin.sum_univ_two,h₁] at hh
      apply mul_left_cancel₀ (mul_ne_zero hr he)
      linear_combination -hh
    have hy : Y (physicalSamples q)*T = T*Y (physicalSamples q) := by
      simp only [Y,C,physicalSamples,sub_mul,mul_sub,add_mul,mul_add,ht]
    rw [physical_Y] at hy
    have hh := congrArg (fun A : Mat => A 0 1) hy
    simp [Matrix.mul_apply,Fin.sum_univ_two] at hh
    apply mul_left_cancel₀ (show (q.k:ℂ) ≠ 0 by exact_mod_cast hk)
    linear_combination -hh/2
  refine ⟨T 1 1,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h₁,h₂,h₃]

theorem proportional {A : ℝ → Mat} (ht : T.det ≠ 0)
    (ha : ∀ x : ℝ, A x * T = T * Chart.matrix q x)
    (hb : ∀ x : ℝ, A x * V = V * Chart.matrix q x) :
    ∃ a : ℂ, V = a • T := by
  have hu := isUnit_iff_ne_zero.mpr ht
  have hc (x : ℝ) : Chart.matrix q x * (T⁻¹ * V) = (T⁻¹ * V) * Chart.matrix q x := by
    have hd := congrArg (fun B : Mat => T⁻¹ * B * T⁻¹) (ha x)
    simp only [← mul_assoc,nonsing_inv_mul _ hu,one_mul] at hd
    rw [mul_assoc _ T,mul_nonsing_inv _ hu,mul_one] at hd
    rw [← mul_assoc,← hd,mul_assoc,hb,mul_assoc]
  obtain ⟨a,ha⟩ := central q hc
  refine ⟨a,?_⟩
  have hb := congrArg (fun B : Mat => T * B) ha
  simpa only [← mul_assoc,mul_nonsing_inv _ hu,one_mul,mul_smul_comm,mul_one] using hb

theorem param_inj (he : params p = params q) : p = q :=
  Winding.Decode.eq_of_fields (congrArg Prod.fst he) (congrArg (fun z => z.2.1) he)
    (congrArg (fun z => z.2.2) he)

theorem read_unique {b : Samples} (ha : read b = params p) (hb : Aligned b q V) :
    p = q := param_inj (ha.symm.trans hb.readout)

end CriticalAMO.Orientation
