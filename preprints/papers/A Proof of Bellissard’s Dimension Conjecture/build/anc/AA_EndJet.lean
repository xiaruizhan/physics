module

public import AA_ConePairing

/-! # Finite-jet nondegeneracy of the covariance deformation

For a horizontal parameter variation the Laurent ends are fixed. Only
three Fourier coefficients are needed. In particular this step does not
invoke analytic diagonalization or the small-divisor equation.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndJet
open Matrix ConePairing

private theorem jordan (Q Z : Mat) :
    Q * Z + Z * Q = Q.trace • Z + Z.trace • Q +
      ((Q * Z).trace - Q.trace * Z.trace) • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem eigen_complement {Q Z : Mat} (ht : Q.trace = 1)
    (hi : Q * Q = Q) (hc : Q * Z = Z * Q) :
    Z * (1 - Q) = (Z.trace - (Q * Z).trace) • (1 - Q) := by
  have he : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hi, sub_self]
  have hh := congrArg (fun A : Mat => A * (1 - Q)) (jordan Q Z)
  simp only [add_mul, hc, Matrix.mul_assoc, he, ht, one_mul, one_smul, smul_mul_assoc,
    mul_zero, smul_zero, add_zero] at hh
  rw [← neg_sub ((Q * Z).trace) Z.trace, neg_smul, hc]
  exact eq_neg_of_add_eq_zero_left hh.symm

private theorem right_fix {Q W : Mat} (ht : Q.trace = 1) (hw : W.trace = 0)
    (hq : Q * W = 0) : W * Q = W := by
  simpa [ht, hw, hq] using jordan Q W

/-- Constant-term cancellation at either end. For the lower Laurent
end, Z and X are the first two coefficients of the nonnegative modes
after removing the gauge. W and V are the -1 and 0 coefficients of
M⁻¹ δC. The other end exchanges P and Q and replaces η by η⁻¹. -/
theorem end_trace {Q C Z X V W : Mat} {η : ℂ}
    (ht : Q.trace = 1) (hi : Q * Q = Q)
    (hc : Q * Z = Z * Q)
    (hx : Q * X - η • (X * Q) = C * Z - Z * C)
    (hv : V.trace = 0) (hw : W.trace = 0)
    (hq : Q * W = 0) (he : Q * V = C * W) :
    (Z * V).trace + (X * W).trace = 0 := by
  let a := Z.trace - (Q * Z).trace
  have ha : Z * (1 - Q) = a • (1 - Q) := eigen_complement ht hi hc
  have hz : Z * W = a • W := by
    have h := congrArg (fun A : Mat => A * W) ha
    simpa only [Matrix.mul_assoc, smul_mul_assoc, sub_mul, one_mul, hq, sub_zero] using h
  have hV : (Z * V).trace - (Z * (C * W)).trace = -a * (C * W).trace := by
    have h := congrArg (fun A : Mat => (A * V).trace) ha
    simp only [Matrix.mul_assoc, smul_mul_assoc, sub_mul, one_mul, he, mul_sub,
      trace_sub, trace_smul, smul_eq_mul, hv, zero_sub, mul_neg] at h
    rw [neg_mul]
    exact h
  have hX := congrArg (fun A : Mat => (A * W).trace) hx
  simp only [sub_mul, smul_mul_assoc, Matrix.mul_assoc, hq, mul_zero, smul_zero, sub_zero,
    hz, mul_smul_comm, trace_sub, trace_smul, smul_eq_mul] at hX
  rw [trace_mul_comm Q, Matrix.mul_assoc, right_fix ht hw hq] at hX
  linear_combination hV + hX

end CriticalAMO.EndJet
