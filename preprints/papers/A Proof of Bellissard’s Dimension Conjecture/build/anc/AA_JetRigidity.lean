module

public import AA_Deformation

/-! # The deformation lies in the tangent plane and survives the gauge quotient -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Deformation
open Matrix Tangent

variable {e s t η : ℂ} {U X Y Z : Mat}

private theorem mixed (e s t : ℂ) (U X : Mat) (η : ℂ) :
    polar (c0 e s t) (Tangent.comm U (q0 t)) +
      polar (q0 t) (middle (c0 e s t) (q0 t) U X η) = 0 := by
  simp [polar, q0, c0, middle, Tangent.comm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem mixed' (e s t : ℂ) (U Y : Mat) (η : ℂ) :
    polar (c0 e s t) (Tangent.comm (p0 t) U) +
      polar (p0 t) (-middle (c0 e s t) (p0 t) U Y η⁻¹) = 0 := by
  simp [polar, p0, c0, middle, Tangent.comm, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

private theorem end_conditions (t : ℂ) (U : Mat) :
    (Tangent.comm (p0 t) U).trace = 0 ∧ (Tangent.comm U (q0 t)).trace = 0 ∧
    polar (p0 t) (Tangent.comm (p0 t) U) = 0 ∧
    polar (q0 t) (Tangent.comm U (q0 t)) = 0 := by
  simp [polar, Tangent.comm, trace_fin_two, p0, q0, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  (repeat' apply And.intro) <;> ring

/-- The degree-one coefficient of the covariance identity. -/
def firstMode (C P Q U X Z : Mat) (η : ℂ) : Mat :=
  η • (X*C) - C*X - (U+U)*P + P*(U+U) + Q*Z - η^2 • (Z*Q)

set_option maxHeartbeats 900000 in
private theorem constant_coefficient (e s t : ℂ) (U X Z : Mat) (η : ℂ) :
    polar (c0 e s t) (middle (c0 e s t) (q0 t) U X η) +
      polar (p0 t) (Tangent.comm U (q0 t)) +
      polar (q0 t) (Tangent.comm (p0 t) U) =
    polar (q0 t) (firstMode (c0 e s t) (p0 t) (q0 t) U X Z η) := by
  simp [polar, firstMode, middle, Tangent.comm, p0, q0, c0, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  ring

theorem jet_mem (hb : Balanced (c0 e s t) (p0 t) (q0 t) U X Y η)
    (hm : firstMode (c0 e s t) (p0 t) (q0 t) U X Z η = 0) :
    jet (c0 e s t) (p0 t) (q0 t) U X η ∈ V (c0 e s t) (p0 t) (q0 t) := by
  obtain ⟨a,b,c,d⟩ := end_conditions t U
  rw [mem_V]
  unfold conditions jet
  refine ⟨a,b,c,d,?_,mixed e s t U X η,?_⟩
  · unfold Balanced at hb
    dsimp only
    rw [hb]
    exact mixed' e s t U Y η
  · dsimp only
    rw [constant_coefficient e s t U X Z η, hm]
    simp [polar]

def adj (C : Mat) : Mat := C.trace • (1 : Mat) - C

private theorem end_data (e s t : ℂ) :
    (q0 t).trace = 1 ∧ q0 t * q0 t = q0 t ∧
    (p0 t).trace = 1 ∧ p0 t * p0 t = p0 t ∧
    q0 t * adj (c0 e s t) = c0 e s t * -(1 - q0 t) ∧
    p0 t * adj (c0 e s t) = c0 e s t * -(1 - p0 t) := by
  refine ⟨by simp [trace_fin_two, q0], ?_, by simp [trace_fin_two, p0], ?_, ?_, ?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [q0, p0, c0, adj, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- For a horizontal derivative D the Laurent ends are fixed. -/
def response (C P Q U X Y D : Mat) : ℂ :=
  Deformation.horizontal U X Y (adj C * D) (-(1-Q) * D) (-(1-P) * D)

private theorem fixed_ends {D : Mat}
    (hD : (D, (0 : Mat), (0 : Mat)) ∈ V (c0 e s t) (p0 t) (q0 t)) :
    (adj (c0 e s t) * D).trace = 0 ∧ (-(1-q0 t) * D).trace = 0 ∧
    (-(1-p0 t) * D).trace = 0 := by
  obtain ⟨-, -, -, -, hp,hq,hc⟩ := mem_V.mp hD
  have hz (A : Mat) : polar A 0 = 0 := by simp [polar]
  obtain ⟨ht, -, ht', -⟩ := end_data e s t
  simp only [hz,zero_add,add_zero,polar_trace,ht,ht',one_smul] at hc hp hq
  simp only [adj,neg_mul,trace_neg,hc,hq,hp,neg_zero,and_self]

theorem jet_not_gauge {D : Mat}
    (hb : Balanced (c0 e s t) (p0 t) (q0 t) U X Y η)
    (hD : (D, (0 : Mat), (0 : Mat)) ∈ V (c0 e s t) (p0 t) (q0 t))
    (hn : response (c0 e s t) (p0 t) (q0 t) U X Y D ≠ 0) :
    jet (c0 e s t) (p0 t) (q0 t) U X η ∉ G (c0 e s t) (p0 t) (q0 t) := by
  obtain ⟨ht,hi,ht',hi',he,he'⟩ := end_data e s t
  obtain ⟨hv,hw,hr⟩ := fixed_ends hD
  refine not_gauge ht hi ht' hi' hb hv hw hr ?_ ?_ ?_ ?_ hn
  · rw [← Matrix.mul_assoc, mul_neg, mul_sub, hi, mul_one, sub_self, neg_zero, zero_mul]
  · rw [← Matrix.mul_assoc, he, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc, mul_neg, mul_sub, hi', mul_one, sub_self, neg_zero, zero_mul]
  · rw [← Matrix.mul_assoc, he', Matrix.mul_assoc]

theorem horizontal_fixed (e s t : ℂ) :
    ((Tangent.horizontal e s t).1, (0 : Mat), (0 : Mat)) = Tangent.horizontal e s t := by
  unfold Tangent.horizontal
  split_ifs <;> simp [paramJet] <;> ext i j <;> fin_cases i <;> fin_cases j <;> rfl

end CriticalAMO.Deformation
