module

public import AA_FrameReadout

/-! # Trace constraints for the ordinary chart (Unitary §12.3)

The rank-one condition needs only trace one and determinant zero.
Three samples of the unimodular Laurent polynomial give all remaining
quadratic identities, independently of the choice of basis.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Normal
open Tangent Matrix
open scoped ComplexConjugate

structure Data (C P Q : Mat) : Prop where
  real : C.map (starRingEnd ℂ) = C
  lower : 1 ≤ C.det.re
  trace : Q.trace = 1
  singular : Q.det = 0
  conjugate : P = Q.map (starRingEnd ℂ)
  unit : ∀ T : ℂ, T ≠ 0 → (C - T • P - T⁻¹ • Q).det = 1

variable {C P Q B : Mat}

theorem expansion (C P Q : Mat) (x y : ℂ) :
    (C - x • P - y • Q).det = C.det + x^2 * P.det + y^2 * Q.det
      - x * (C.trace * P.trace - (C*P).trace)
      - y * (C.trace * Q.trace - (C*Q).trace)
      + x*y * (P.trace * Q.trace - (P*Q).trace) := by
  simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem trace_conjugate (C : Mat) : conj C.trace = (C.map (starRingEnd ℂ)).trace := by
  simp [trace_fin_two]

theorem det_conjugate (C : Mat) : conj C.det = (C.map (starRingEnd ℂ)).det := by
  simp [det_fin_two]

theorem sandwich (P C : Mat) (hp : P.det = 0) : P*C*P = (P*C).trace • P := by
  have he : P*C*P = (P*C).trace • P - P.det • C.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two, det_fin_two, adjugate_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  simpa [hp] using he

theorem CH (C : Mat) : C*C = C.trace • C - C.det • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

namespace Data
variable (D : Data C P Q)
include D

theorem tr_real : (C.trace.re : ℂ) = C.trace :=
  Complex.conj_eq_iff_re.mp (by rw [trace_conjugate,D.real])

theorem det_real : (C.det.re : ℂ) = C.det :=
  Complex.conj_eq_iff_re.mp (by rw [det_conjugate,D.real])

theorem det_ne : C.det ≠ 0 := by
  have hh := D.lower
  intro h
  rw [h,Complex.zero_re] at hh
  exact one_ne_zero (le_antisymm hh zero_le_one)

theorem traceP : P.trace = 1 := by
  rw [D.conjugate, ← trace_conjugate, D.trace, map_one]

theorem detP : P.det = 0 := by
  rw [D.conjugate, ← det_conjugate, D.singular, map_zero]

theorem P_idem : P*P = P := by simp [CH P,D.traceP,D.detP]

theorem Q_idem : Q*Q = Q := by simp [CH Q,D.trace,D.singular]

theorem constraints :
    (P*Q).trace = C.det ∧ (C*P).trace = C.trace ∧ (C*Q).trace = C.trace := by
  have h (x : ℂ) (hx : x ≠ 0) :
      C.det - (P*Q).trace - x*(C.trace - (C*P).trace) -
        x⁻¹*(C.trace - (C*Q).trace) = 0 := by
    have he := D.unit x hx
    rw [expansion, D.traceP, D.trace, D.detP, D.singular, mul_inv_cancel₀ hx] at he
    linear_combination he
  have h₁ := h 1 one_ne_zero
  have h₂ := h (-1) (by norm_num)
  have h₃ := h 2 two_ne_zero
  norm_num at h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · linear_combination -h₁/2 - h₂/2
  · linear_combination -h₁/2 - h₂/6 + 2*h₃/3
  · linear_combination h₁ - h₂/3 - 2*h₃/3

theorem triple : conj (C*P*Q).trace = (C*Q*P).trace := by
  have hp : P.map (starRingEnd ℂ) = Q := by
    rw [D.conjugate]
    ext i j
    simp
  rw [trace_conjugate, Matrix.map_mul, Matrix.map_mul, D.real, hp, ← D.conjugate]

end Data

def change (B C : Mat) := B⁻¹ * C * B

theorem change_mul (hB : B.det ≠ 0) (C P : Mat) :
    change B (C*P) = change B C * change B P := by
  simp only [change, mul_assoc, ← mul_assoc B B⁻¹,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB), one_mul]

theorem change_trace (hB : B.det ≠ 0) (C : Mat) : (change B C).trace = C.trace := by
  rw [change,trace_mul_comm,← mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),one_mul]

theorem change_det (hB : B.det ≠ 0) (C : Mat) : (change B C).det = C.det := by
  rw [change,det_mul,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  field_simp

theorem change_eq (hB : B.det ≠ 0) {A : Mat} :
    change B C = A ↔ C*B = B*A := by
  constructor
  · intro h
    rw [← h,change,← mul_assoc,← mul_assoc,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB),one_mul]
  · intro h
    rw [change,mul_assoc,h,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),one_mul]

end CriticalAMO.Normal
