module

public import AA_CenterFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Uniform energy bound for small-height periodic centers -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Matrix Periodic
open Tangent (Mat c0 p0 q0)
open Complex (I)

variable {e s t z : ℂ} {q : ℕ} {r k : ℝ}

theorem large_step (he : 8 ≤ ‖e‖) (hs : ‖s‖ = 1)
    (ht : ‖t‖ ≤ 1/2) (hz : ‖z‖ = 1) {x y : ℂ} (hy : ‖y‖ ≤ ‖x‖) :
    let a := (e - s*t - z - z⁻¹)*x + (s + t*z⁻¹)*y
    let b := (-s - t*z)*x + s*t*y
    4*‖x‖ ≤ ‖a‖ ∧ ‖b‖ ≤ ‖a‖ := by
  have hi : ‖z⁻¹‖ = 1 := by rw [norm_inv, hz, inv_one]
  have hst : ‖s*t‖ ≤ 1/2 := by simpa [norm_mul, hs] using ht
  have h₁ : 11/2 ≤ ‖e - s*t - z - z⁻¹‖ := by
    linarith [norm_le_norm_sub_add e (s*t), norm_le_norm_sub_add (e-s*t) z,
      norm_le_norm_sub_add (e-s*t-z) z⁻¹]
  have h₂ : ‖s + t*z⁻¹‖ ≤ 3/2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hs, hi]
    linarith
  have h₃ : ‖-s - t*z‖ ≤ 3/2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, norm_mul, hs, hz]
    linarith
  dsimp only
  have ha := norm_sub_le ((e - s*t - z - z⁻¹)*x + (s + t*z⁻¹)*y) ((s + t*z⁻¹)*y)
  rw [add_sub_cancel_right, norm_mul, norm_mul (s + t*z⁻¹)] at ha
  have hb := norm_add_le ((-s - t*z)*x) (s*t*y)
  rw [norm_mul, norm_mul (s*t)] at hb
  constructor <;> nlinarith [norm_nonneg x, norm_nonneg y]

theorem large_product (he : 8 ≤ ‖e‖) (hs : ‖s‖ = 1) (ht : ‖t‖ ≤ 1/2)
    (p : ℕ → Circle) (D : Mat) (hD : ‖D 1 0‖ ≤ ‖D 0 0‖) (q : ℕ) :
    let B := leftProduct (factors e s t p) q * D
    ‖B 1 0‖ ≤ ‖B 0 0‖ ∧ ‖D 0 0‖ ≤ ‖B 0 0‖ ∧ (0 < q → 4 * ‖D 0 0‖ ≤ ‖B 0 0‖) := by
  induction q with
  | zero => simpa [leftProduct] using hD
  | succ i ih =>
    rw [leftProduct, Matrix.mul_assoc]
    let E := leftProduct (factors e s t p) i * D
    let A := factors e s t p i * E
    have hh : 4 * ‖E 0 0‖ ≤ ‖A 0 0‖ ∧ ‖A 1 0‖ ≤ ‖A 0 0‖ := by
      have h := large_step he hs ht (Circle.norm_coe (p i)) (x := E 0 0) (y := E 1 0) ih.1
      simpa [A, factors, ConePairing.laurent, RotationJet.z, c0, p0, q0, Matrix.mul_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two, mul_comm t (p i:ℂ), mul_comm t (p i:ℂ)⁻¹] using h
    have hle : ‖D 0 0‖ ≤ ‖E 0 0‖ := ih.2.1
    exact ⟨hh.2, by change _ ≤ ‖A 0 0‖; linarith [hh.1, norm_nonneg (E 0 0)],
      fun _ => (mul_le_mul_of_nonneg_left hle (by norm_num : (0:ℝ) ≤ 4)).trans hh.1⟩

/-- Bound for every center of every period, valid even when e and s
are initially complex. It does not presuppose reality of the roots. -/
theorem center_energy_lt_eight (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hk : |k| ≤ 1/2) (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hz : center (root r) q e s (I*k) = 0) : ‖e‖ < 8 := by
  by_contra! he
  have hs := center_unit hq hη h hz
  have ht : ‖I*(k:ℂ)‖ ≤ 1/2 := by simpa using hk
  let p := phases r (centerPhase q)
  let D := leftProduct (factors e s (I*k) p) q
  have hd : D.det = 1 := factors_det h p q
  have htr : D.trace = 0 := (factors_trace hq hη _ _ _).trans hz
  have hsq : (D*D) 0 0 = -1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    rw [det_fin_two] at hd
    rw [trace_fin_two] at htr
    linear_combination D 0 0 * htr - hd
  have h₁ : ‖D 1 0‖ ≤ ‖D 0 0‖ ∧ 4 ≤ ‖D 0 0‖ := by
    have hb := large_product he hs ht p 1 (by simp) q
    simpa [D] using And.intro hb.1 (hb.2.2 hq)
  have h₂ : ‖D 0 0‖ ≤ ‖(D*D) 0 0‖ := (large_product he hs ht p D h₁.1 q).2.1
  rw [hsq, norm_neg, norm_one] at h₂
  linarith [h₁.2]

end CriticalAMO.Chambers
