module

public import AA_WronskianMoments
public import AA_WronskianKernel

/-! # Self-pairing on periodic cycles, including repeated phases -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle
open Tangent (Jet Mat c0 p0 q0)
open Complex (I)

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k : ℝ} {s : ℂ}

namespace Cycle
variable (c : Cycle S h e s k)

def pairing (i : ι) (t : Circle) (B : Mat) :=
  (B * (N e s k t * (c.A (S i) * quot t (c.a i) k - quot t (c.a i) k * c.A i))).trace

theorem pairing_sum (hs : Surface e s k) (t : Circle) (B : Mat) :
    ∑ i, c.pairing i t B = (B * (N e s k t * eval z c.jet t)).trace := by
  rw [← c.jet_sum hs]
  simp only [pairing,Finset.mul_sum, Matrix.trace_sum]

theorem off_diagonal (hs : Surface e s k) (i : ι) {t : Circle} (ht : t ≠ c.a i) (B : Mat) :
    c.pairing i t B = kernel (c.point i) t *
      ((F e s k t * B * N e s k t * c.A (S i)).trace - (B * c.A i).trace) := by
  have hq : quot t (c.a i) k =
      kernel (c.point i) t • (F e s k t - F e s k (c.a i)) :=
    ConePairing.quotient_eq (z := z) Circle.coe_injective Circle.coe_ne_zero
      _ _ _ ht
  unfold pairing
  rw [hq,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,mul_sub,sub_mul,c.commute hs,
    sub_sub_sub_cancel_right,Matrix.mul_smul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    mul_sub,← mul_assoc (N e s k t) (F e s k t),(hs.inv t).1,one_mul,mul_sub,trace_sub]
  simp only [← mul_assoc]
  rw [trace_mul_comm _ (F e s k t)]
  simp only [mul_assoc]

theorem diagonal (hs : Surface e s k) (i : ι) (B : Mat) :
    c.pairing i (c.a i) B =
      ((B*c.A i - c.A i*B) * (N e s k (c.a i) * quot (c.a i) (c.a i) k)).trace := by
  unfold pairing
  rw [← c.transport hs, mul_sub]
  simp only [← mul_assoc,(hs.inv (c.a i)).1,one_mul,mul_sub,sub_mul,trace_sub]
  rw [trace_mul_comm _ (c.A i)]
  simp only [mul_assoc]

theorem self_pairing (hs : Surface e s k) : c.L c.jet = 0 := by
  classical
  let f (i j : ι) := if c.a j = c.a i then 0 else
    kernel (c.point i) (c.point j) * (c.A j * c.A i).trace
  let g (i j : ι) := c.pairing i (c.a j) (c.A j) - (f (S i) (S j) - f i j)
  have he (i j : ι) : g i j + g j i = 0 := by
    have hh (i j : ι) : f (S i) (S j) = if c.a j = c.a i then 0 else
        kernel (c.point i) (c.point j) * (c.A (S j) * c.A (S i)).trace := by
      unfold f
      rw [c.orbit.kernel_invariant c.orbit,c.phase,c.phase]
      simp [rot]
    by_cases h : c.a j = c.a i
    · unfold g
      rw [hh,hh,ite_eq_left h,ite_eq_left h.symm]
      have h₁ := c.diagonal hs i (c.A j)
      have h₂ := c.diagonal hs j (c.A i)
      rw [h] at h₂
      simp only [f,h,ite_true,sub_zero,h₁,h₂,sub_mul,trace_sub]
      ring
    unfold g
    rw [hh,hh,ite_eq_right h,ite_eq_right (Ne.symm h),
      c.off_diagonal hs i h,c.off_diagonal hs j (Ne.symm h),
      c.transport hs i,c.transport hs j]
    simp only [f,ite_eq_right h,ite_eq_right (Ne.symm h),point]
    ring
  have hz : (∑ i, ∑ j, g i j) = 0 := by
    have ht : (∑ i, ∑ j, (g i j + g j i)) = 0 := by simp [he]
    simp only [Finset.sum_add_distrib] at ht
    rw [Finset.sum_comm (f := fun i j => g j i)] at ht
    linear_combination ht/2
  simp only [g, Finset.sum_sub_distrib, sum_shift S f, sub_self, sub_zero] at hz
  rw [Finset.sum_comm] at hz
  simpa only [L,pairing_sum c hs] using hz

theorem L_add (U V : Jet) : c.L (U+V) = c.L U + c.L V := by
  have h (t : Circle) : eval z (U+V) t = eval z U t + eval z V t := by
    simp only [eval,ConePairing.laurent,Prod.fst_add,Prod.snd_add,smul_add]; abel
  simp only [L,h,mul_add,trace_add,Finset.sum_add_distrib]

theorem L_sub (U V : Jet) : c.L (U-V) = c.L U - c.L V := by
  rw [eq_sub_iff_add_eq,← c.L_add,sub_add_cancel]

theorem L_smul (t : ℂ) (U : Jet) : c.L (t • U) = t * c.L U := by
  have h (a : Circle) : eval z (t • U) a = t • eval z U a := by
    simp only [eval,ConePairing.laurent,Prod.smul_fst,Prod.smul_snd,smul_sub]
    rw [smul_comm t (z a),smul_comm t (z a)⁻¹]
  simp only [L,h,Matrix.mul_smul,trace_smul,smul_eq_mul,Finset.mul_sum]

theorem L_gauge (hs : Surface e s k) (U : Mat) :
    c.L (Tangent.gauge (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) U) = 0 := by
  have hh (a : Circle) :
      eval z (Tangent.gauge (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) U) a =
      U * F e s k a - F e s k a * U := by
    simp only [F,eval,Tangent.gauge_apply,Tangent.comm,ConePairing.laurent,mul_sub,sub_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_sub]
    abel
  have ht (i : ι) :
      (c.A i * (N e s k (c.a i) * (U * F e s k (c.a i) - F e s k (c.a i) * U))).trace =
      (c.A (S i) * U).trace - (c.A i * U).trace := by
    rw [mul_sub,← mul_assoc (N e s k (c.a i)) (F e s k (c.a i)),(hs.inv _).1,one_mul,mul_sub,
      trace_sub,← c.transport hs]
    simp only [← mul_assoc]
    rw [trace_mul_comm _ (F e s k (c.a i))]
    simp only [mul_assoc]
  simp only [L,hh,ht,Finset.sum_sub_distrib]
  rw [Equiv.sum_comp S (fun i => (c.A i * U).trace),sub_self]

end Cycle
end CriticalAMO.Wronskian
