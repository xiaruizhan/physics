module

public import AA_WronskianCycle
public import AA_JetRigidity

/-! # The four finite moments of a normalized real cycle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle Chambers
open Tangent (Jet Mat c0 p0 q0)
open Complex (I)

def Surface (e : ℝ) (s : ℂ) (k : ℝ) :=
  (e:ℂ)*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k : ℝ} {s : ℂ}

theorem Surface.inv (hs : Surface e s k) (a : Circle) :
    N e s k a * F e s k a = 1 ∧ F e s k a * N e s k a = 1 :=
  inverse_products (z := z) (x := a) hs (Circle.coe_ne_zero _)

theorem Surface.det (hs : Surface e s k) (a : Circle) :
    (F e s k a).det = 1 :=
  det_laurent (z := z) (a := a) hs (Circle.coe_ne_zero _)

namespace Cycle
variable (c : Cycle S h e s k)

theorem transport (hs : Surface e s k) (i : ι) :
    F e s k (c.a i) * c.A i * N e s k (c.a i) = c.A (S i) := by
  obtain ⟨ε,hε,h₁,h₂⟩ := c.step i
  rw [A,rank_transport (hs.det _) (hs.inv _).1,h₁,h₂]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [A,rankJ,mul_pow,hε]
  all_goals linear_combination c.x (S i)*c.y (S i)*hε

theorem commute (hs : Surface e s k) (i : ι) :
    c.A (S i) * F e s k (c.a i) = F e s k (c.a i) * c.A i := by
  rw [← c.transport hs i,mul_assoc _ (N e s k (c.a i)), (hs.inv _).1,mul_one]

def U := (2:ℂ)⁻¹ • ∑ i, c.A i
def X := ∑ i, (c.point i)⁻¹ • c.A i
def Y := ∑ i, c.point i • c.A i
def Z := ∑ i, (c.point i)⁻¹^2 • c.A i
def jet := Deformation.jet (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) c.U c.X (root h)

theorem U_add : c.U + c.U = ∑ i, c.A i := by unfold U; module

theorem X_step : (∑ i, (c.point i)⁻¹ • c.A (S i)) = root h • c.X := by
  rw [X,← Equiv.sum_comp S (fun i => (c.point i)⁻¹ • c.A i)]
  have hη : root h ≠ 0 := Circle.coe_ne_zero _
  simp only [c.orbit.step,mul_inv,mul_smul,Finset.smul_sum,smul_inv_smul₀ hη]

theorem Y_step : (∑ i, c.point i • c.A (S i)) = (root h)⁻¹ • c.Y := by
  rw [Y,← Equiv.sum_comp S (fun i => c.point i • c.A i)]
  have hη : root h ≠ 0 := Circle.coe_ne_zero _
  simp only [c.orbit.step,mul_smul,Finset.smul_sum,inv_smul_smul₀ hη]

theorem Z_step : (∑ i, (c.point i)⁻¹^2 • c.A (S i)) = (root h)^2 • c.Z := by
  rw [Z,← Equiv.sum_comp S (fun i => (c.point i)⁻¹^2 • c.A i)]
  have hη : root h ≠ 0 := Circle.coe_ne_zero _
  simp only [c.orbit.step,mul_inv,mul_pow,inv_pow,mul_smul,Finset.smul_sum,
    smul_inv_smul₀ (pow_ne_zero 2 hη)]

theorem right_sum (B : ι → Mat) (D P Q : Mat) :
    (∑ i, B i * (D - c.point i • P - (c.point i)⁻¹ • Q)) =
      (∑ i, B i) * D - (∑ i, c.point i • B i) * P - (∑ i, (c.point i)⁻¹ • B i) * Q := by
  simp only [mul_sub,Matrix.mul_smul,Matrix.smul_mul,Finset.sum_sub_distrib,Finset.sum_mul]

theorem left_sum (B : ι → Mat) (D P Q : Mat) :
    (∑ i, (D - c.point i • P - (c.point i)⁻¹ • Q) * B i) =
      D * (∑ i, B i) - P * (∑ i, c.point i • B i) - Q * (∑ i, (c.point i)⁻¹ • B i) := by
  simp only [sub_mul,Matrix.mul_smul,Matrix.smul_mul,Finset.sum_sub_distrib,Finset.mul_sum]

theorem balance (hs : Surface e s k) :
    Deformation.Balanced (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) c.U c.X c.Y (root h) := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => c.commute hs i
  change (∑ i, (fun j => c.A (S j)) i *
      (c0 e s (I*k) - c.point i • p0 (I*k) - (c.point i)⁻¹ • q0 (I*k))) =
    ∑ i, (c0 e s (I*k) - c.point i • p0 (I*k) - (c.point i)⁻¹ • q0 (I*k)) * c.A i at he
  rw [c.right_sum (fun j => c.A (S j)),c.left_sum] at he
  change (∑ i, c.A (S i)) * _ - _ - _ =
    _ * (∑ i, c.A i) - _ * c.Y - _ * c.X at he
  simp only [Equiv.sum_comp S c.A,c.X_step,c.Y_step,Matrix.smul_mul,← c.U_add,add_mul,mul_add] at he
  unfold Deformation.Balanced Deformation.middle Tangent.comm
  rw [← sub_eq_zero] at he ⊢
  rw [← he]
  abel

theorem first (hs : Surface e s k) :
    Deformation.firstMode (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) c.U c.X c.Z (root h) = 0 := by
  have he := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ =>
    congrArg (fun m => (c.point i)⁻¹ • m) (c.commute hs i)
  let B := fun i => (c.point i)⁻¹ • c.A (S i)
  let D := fun i => (c.point i)⁻¹ • c.A i
  have he' : (∑ i, B i *
      (c0 e s (I*k) - c.point i • p0 (I*k) - (c.point i)⁻¹ • q0 (I*k))) =
      ∑ i, (c0 e s (I*k) - c.point i • p0 (I*k) - (c.point i)⁻¹ • q0 (I*k)) * D i := by
    simp only [B,D,Matrix.smul_mul,Matrix.mul_smul]
    exact he
  rw [c.right_sum,c.left_sum] at he'
  have hn (i : ι) : c.point i ≠ 0 := Circle.coe_ne_zero _
  simp only [B,D,smul_inv_smul₀ (hn _),← mul_smul,← sq,c.X_step,c.Z_step,
    Equiv.sum_comp S c.A,Matrix.smul_mul] at he'
  unfold Deformation.firstMode
  rw [c.U_add]
  unfold X Z at he' ⊢
  rw [← sub_eq_zero] at he'
  rw [← he']
  abel

theorem jet_mem (hs : Surface e s k) :
    c.jet ∈ Tangent.V (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k)) :=
  Deformation.jet_mem (c.balance hs) (c.first hs)

def quot (t x : Circle) (k : ℝ) : Mat :=
  ConePairing.quotient z (p0 (I*k)) (q0 (I*k)) (t,x)

private theorem middle_eq {U X Y C Q P : Mat} {η : ℂ}
    (hb : Deformation.Balanced C P Q U X Y η) :
    Deformation.middle C Q U X η = (2:ℂ)⁻¹ •
      (Deformation.middle C Q U X η - Deformation.middle C P U Y η⁻¹) := by
  unfold Deformation.Balanced at hb
  rw [hb]
  module

theorem jet_sum (hs : Surface e s k) (t : Circle) :
    (∑ i, (c.A (S i) * quot t (c.a i) k - quot t (c.a i) k * c.A i)) =
      eval z c.jet t := by
  let P := p0 (I*k)
  let Q := q0 (I*k)
  let D := (2:ℂ)⁻¹ • (z t • P - (z t)⁻¹ • Q)
  let R := -((2:ℂ)⁻¹ • P)
  let T := (2:ℂ)⁻¹ • Q
  have hq (i : ι) : quot t (c.a i) k = D - c.point i • R - (c.point i)⁻¹ • T := by
    simp only [quot,ConePairing.quotient,D,R,T,P,Q,point]
    module
  simp only [hq, Finset.sum_sub_distrib]
  rw [c.right_sum (fun j => c.A (S j)),c.left_sum]
  have h₁ : ∑ i, c.point i • c.A i = c.Y := rfl
  have h₂ : ∑ i, (c.point i)⁻¹ • c.A i = c.X := rfl
  simp only [Equiv.sum_comp S c.A,c.X_step,c.Y_step,h₁,h₂]
  simp only [eval,jet,Deformation.jet,ConePairing.laurent]
  rw [middle_eq (c.balance hs)]
  simp only [Deformation.middle,Tangent.comm,U,D,R,T,P,Q,mul_sub,sub_mul,mul_neg,neg_mul,
    Matrix.smul_mul, Matrix.mul_smul]
  module

end Cycle
end CriticalAMO.Wronskian
