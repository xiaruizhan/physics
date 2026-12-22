module

public import AA_NormalBasis

/-! # Reduction of the ordinary output to the real standard form

For d > 1 the conjugate triple trace forces the modulus of s. At d = 1
the two idempotents coincide and the Harper convention is s = −1.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Normal
open Matrix Tangent
open scoped ComplexConjugate

variable {C P Q B : Mat} {e s t : ℂ}

theorem constant_term (ht : t ≠ 0) (hc : C.trace = e)
    (hp : (C*p0 t).trace = e) (hq : (C*q0 t).trace = e) :
    C = c0 e (C 0 1) t := by
  simp [trace_fin_two, p0, q0, Matrix.mul_apply, Fin.sum_univ_two] at hc hp hq
  have h : C 1 0 = -C 0 1 := by
    apply mul_right_cancel₀ ht
    linear_combination hp - hq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c0,h]
  · linear_combination hp
  · linear_combination hc - hp

theorem harper_projection (ht : Q.trace = 1) (hd : Q.det = 0)
    (hp : (p0 0 * Q).trace = 1) (hq : (c0 e (-1) 0 * Q).trace = e) :
    Q = q0 0 := by
  simp only [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ht hd hp hq
  simp [p0,c0] at hp hq
  have h₀ : Q 0 0 = 1 := hp
  have h₁ : Q 1 1 = 0 := by linear_combination ht - hp
  rw [h₀] at hq
  have h₂ : Q 0 1 = Q 1 0 := by linear_combination hq
  have h₃ : Q 1 0 = 0 := by
    apply mul_self_eq_zero.mp
    rw [h₁,h₂] at hd
    linear_combination -hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q0,h₀,h₁,h₂,h₃]

theorem det_relation (h : (c0 e s t).det = 1-t^2) :
    e*s*t + (1-t^2)*(s^2-1) = 0 := by
  simp [c0,det_fin_two] at h
  linear_combination h

theorem reverse_triple (e s t : ℂ) :
    (c0 e s t * q0 t * p0 t).trace = (1-t^2)*(e-s*t) := by
  simp [trace_fin_two, c0, p0, q0]
  ring

/-- The real trace data rule out the spurious branch s ∈ iℝ of the
scalar surface equation: one also needs the conjugate triple trace. -/
theorem unit_of_triple (ht : t ≠ 0) (hd : 1-t^2 ≠ 0)
    (he : conj e = e) (ht' : conj t = -t)
    (hs : e*s*t + (1-t^2)*(s^2-1) = 0)
    (h : conj (e + (1-t^2)*(s*t)) = (1-t^2)*(e-s*t)) : ‖s‖ = 1 := by
  rw [map_add, map_mul, map_sub, map_one, map_pow, map_mul, ht', he] at h
  have h₁ : (1-t^2)*t^2*(s*conj s-1) = 0 := by
    linear_combination t^2 * hs - s*t * h
  have h₂ := sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left (mul_ne_zero hd (pow_ne_zero 2 ht)))
  have h₃ := congrArg norm h₂
  rw [norm_mul, Complex.norm_conj, norm_one] at h₃
  nlinarith [norm_nonneg s]

namespace Data
variable (D : Data C P Q)
include D

theorem harper_case (hd : C.det = 1) :
    ∃ B : Mat, B.det ≠ 0 ∧ change B C = c0 C.trace (-1) 0 ∧
      change B P = p0 0 ∧ change B Q = q0 0 := by
  obtain ⟨B,hB,hP,hC⟩ := D.harper_basis hd
  obtain ⟨hpq,-,hcq⟩ := D.constraints
  refine ⟨B,hB,hC,hP,harper_projection (e := C.trace)
    ((change_trace hB Q).trans D.trace) ((change_det hB Q).trans D.singular) ?_ ?_⟩
  · rw [← hP,← change_mul hB,change_trace hB,hpq,hd]
  · rw [← hC,← change_mul hB,change_trace hB,hcq]

theorem nondegenerate_case (ht : t ≠ 0) (ht' : conj t = -t) (hd : 1-t^2 = C.det) :
    ∃ (s : ℂ) (B : Mat), B.det ≠ 0 ∧ change B C = c0 C.trace s t ∧
      change B P = p0 t ∧ change B Q = q0 t ∧ ‖s‖ = 1 ∧
      C.trace*s*t + (1-t^2)*(s^2-1) = 0 := by
  obtain ⟨B,hB,hP,hQ⟩ := D.projection_basis ht hd
  obtain ⟨-,hcp,hcq⟩ := D.constraints
  let s := change B C 0 1
  have hC : change B C = c0 C.trace s t := by
    apply constant_term ht (change_trace hB C)
    · rw [← hP, ← change_mul hB, change_trace hB, hcp]
    · rw [← hQ, ← change_mul hB, change_trace hB, hcq]
  have hs : C.trace*s*t + (1-t^2)*(s^2-1) = 0 :=
    det_relation (by rw [← hC,change_det hB,hd])
  refine ⟨s,B,hB,hC,hP,hQ,unit_of_triple ht (hd.trans_ne D.det_ne)
    (Complex.conj_eq_iff_re.mpr D.tr_real) ht' hs ?_, hs⟩
  rw [← (Frame.readout C.trace s t).2.2, ← reverse_triple, ← hC, ← hP, ← hQ,
    ← change_mul hB, ← change_mul hB, ← change_mul hB, ← change_mul hB,
    change_trace hB, change_trace hB, D.triple]

/-- Simultaneous reduction of the constant term and both Laurent
coefficients. The crossing d = 1 is included, with the Harper sign. -/
theorem normal_form :
    ∃ (e : ℝ) (s t : ℂ) (B : Mat), B.det ≠ 0 ∧
      C * B = B * c0 e s t ∧ P * B = B * p0 t ∧ Q * B = B * q0 t ∧
      ‖s‖ = 1 ∧ t.re = 0 ∧ (t = 0 → s = -1) ∧
      (e : ℂ)*s*t + (1-t^2)*(s^2-1) = 0 := by
  let t := (Real.sqrt (C.det.re - 1) : ℂ) * Complex.I
  have hd : 1-t^2 = C.det := by
    unfold t
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr D.lower),
      Complex.I_sq, Complex.ofReal_sub, Complex.ofReal_one, D.det_real]
    ring
  have ht' : conj t = -t := by simp [t]
  have ht₀ : t.re = 0 := by simp [t]
  refine ⟨C.trace.re, ?_⟩
  rw [D.tr_real]
  by_cases ht : t = 0
  · have hh : C.det = 1 := by rw [← hd, ht]; simp
    obtain ⟨B,hB,hC,hP,hQ⟩ := D.harper_case hh
    exact ⟨-1,0,B,hB,(change_eq hB).mp hC,(change_eq hB).mp hP,
      (change_eq hB).mp hQ,by simp,by simp,fun _ => rfl,by ring⟩
  · obtain ⟨s,B,hB,hC,hP,hQ,hs,he⟩ := D.nondegenerate_case ht ht' hd
    exact ⟨s,t,B,hB,(change_eq hB).mp hC,(change_eq hB).mp hP,
      (change_eq hB).mp hQ,hs,ht₀,fun h => (ht h).elim,he⟩

/-- The same basis works for every Laurent argument. -/
theorem transfer :
    ∃ (e : ℝ) (s t : ℂ) (B : Mat), B.det ≠ 0 ∧
      ‖s‖ = 1 ∧ t.re = 0 ∧ (t = 0 → s = -1) ∧
      (e : ℂ)*s*t + (1-t^2)*(s^2-1) = 0 ∧
      ∀ z : ℂ, (C - z • P - z⁻¹ • Q) * B = B * Frame.transfer e s t z := by
  obtain ⟨e,s,t,B,hB,hC,hP,hQ,hs,ht,h₀,he⟩ := D.normal_form
  refine ⟨e,s,t,B,hB,hs,ht,h₀,he,fun z => ?_⟩
  simp only [Frame.transfer,sub_mul,smul_mul_assoc,hC,hP,hQ,mul_sub,mul_smul_comm]

end Data
end CriticalAMO.Normal
