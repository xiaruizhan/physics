module

public import AA_ConePositive
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # Positive initial data for a trace-zero cycle (K8)

No eigenvector is chosen. The initial density is the sum of the rank-one
terms for v and Dv, where D is the full-period transfer matrix.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.PositiveCycle

open Matrix ConePositive
open Tangent (Mat c0 p0 q0)
open ConePairing (laurent)
open scoped ComplexConjugate

def Preserves (k : ℝ) (M : Mat) : Prop :=
  ∀ x y, RealPlane k x y →
    RealPlane k (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y)

variable {k : ℝ} {M N D A : Mat} {x y u v : ℂ}

theorem preserves_one (k : ℝ) : Preserves k 1 := by
  intro x y h
  simpa using h

theorem Preserves.mul (hM : Preserves k M) (hN : Preserves k N) : Preserves k (M * N) := by
  intro x y h
  have hv := hM _ _ (hN _ _ h)
  convert hv using 1 <;> simp only [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem rank_transport (hd : M.det = 1) (hn : N * M = 1) (x y : ℂ) :
    M * rankJ x y * N = rankJ (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) := by
  have hr : M * N = 1 := mul_eq_one_comm.mp hn
  have he : rankJ (M 0 0 * x + M 0 1 * y) (M 1 0 * x + M 1 1 * y) * M =
      M * rankJ x y := by
    rw [det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rankJ, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination (M 0 0 * x + M 0 1 * y) * y * hd
    · linear_combination -(M 0 0 * x + M 0 1 * y) * x * hd
    · linear_combination (M 1 0 * x + M 1 1 * y) * y * hd
    · linear_combination -(M 1 0 * x + M 1 1 * y) * x * hd
  rw [← he, mul_assoc, hr, mul_one]

theorem positive_conj (hM : Preserves k M) (hd : M.det = 1) (hn : N * M = 1)
    (hp : Positive k A) : Positive k (M * A * N) := by
  obtain ⟨x, y, u, v, hx, hu, rfl⟩ := hp
  exact ⟨_, _, _, _, hM x y hx, hM u v hu,
    by rw [mul_add, add_mul, rank_transport hd hn, rank_transport hd hn]⟩

/-- The coefficient of D is det(v, Dv). -/
theorem cycle_rank (hd : D.det = 1) (ht : D.trace = 0) (x y : ℂ) :
    rankJ x y + rankJ (D 0 0 * x + D 0 1 * y) (D 1 0 * x + D 1 1 * y) =
      (x * (D 1 0 * x + D 1 1 * y) - y * (D 0 0 * x + D 0 1 * y)) • D := by
  rw [trace_fin_two] at ht
  have he : D 1 1 = -D 0 0 := eq_neg_of_add_eq_zero_right ht
  rw [det_fin_two, he] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankJ, he]
  · linear_combination -x*y * hd
  · linear_combination x^2 * hd
  · linear_combination -y^2 * hd
  · linear_combination x*y * hd

private theorem real_component (hx : RealPlane k x y) :
    -(rankJ x y) 0 1 - Complex.I * k * (rankJ x y) 0 0 = (r k : ℂ) * ↑‖x‖^2 := by
  simp only [rankJ, of_apply, cons_val_zero, cons_val_one, neg_neg]
  rw [← Complex.mul_conj']
  linear_combination x * hx.1

theorem positive_pair_ne_zero (hx : RealPlane k x y) (hu : RealPlane k u v) (hn : x ≠ 0) :
    rankJ x y + rankJ u v ≠ 0 := by
  intro he
  have h := congrArg (fun W : Mat => -W 0 1 - Complex.I * k * W 0 0) he
  simp only [Matrix.add_apply, Matrix.zero_apply, neg_zero, mul_zero, sub_zero] at h
  have hz : (r k : ℂ) * (↑‖x‖^2 + ↑‖u‖^2) = 0 := by
    linear_combination h - real_component hx - real_component hu
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at hz
  exact (mul_pos (r_pos k) (add_pos_of_pos_of_nonneg
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)) (sq_nonneg _))).ne' hz

theorem cycle_data (hD : Preserves k D) (hd : D.det = 1) (ht : D.trace = 0) :
    let x : ℂ := r k + 1
    let y : ℂ := Complex.I * k
    let u := D 0 0 * x + D 0 1 * y
    let v := D 1 0 * x + D 1 1 * y
    let A := rankJ x y + rankJ u v
    A = (x * v - y * u) • D ∧ A ≠ 0 ∧ Positive k A := by
  have hv : RealPlane k (r k + 1) (Complex.I * k) := by
    simpa [fx] using frame_real k 1 0
  have hn : (r k + 1 : ℂ) ≠ 0 := by
    simpa using Complex.ofReal_ne_zero.mpr (add_pos (r_pos k) zero_lt_one).ne'
  exact ⟨cycle_rank hd ht _ _, positive_pair_ne_zero hv (hD _ _ hv) hn,
    _, _, _, _, hv, hD _ _ hv, rfl⟩

theorem cycle_initial (hD : Preserves k D) (hd : D.det = 1) (ht : D.trace = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Positive k (c • D) ∧ c • D ≠ 0 := by
  obtain ⟨he, hn, hp⟩ := cycle_data hD hd ht
  rw [he] at hn hp
  exact ⟨_, left_ne_zero_of_smul hn, hp, hn⟩

variable {α : Type*} {z : α → ℂ} {a : α} {e s t : ℂ}

theorem det_laurent (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hz : z a ≠ 0) :
    (laurent z (c0 e s t) (p0 t) (q0 t) a).det = 1 := by
  rw [det_fin_two]
  simp [laurent, c0, p0, q0]
  linear_combination h + t^2 * mul_inv_cancel₀ hz

private theorem conj_unit (hs : ‖s‖ = 1) : s * conj s = 1 := by
  rw [Complex.mul_conj', hs]; simp

private theorem preserves_aux {w : ℂ} (hu : e*t + (1-t^2)*(s-conj s) = 0)
    (he : conj e = e) (ht : t = Complex.I * k) (hw : ‖w‖ = 1) (hv : RealPlane k x y) :
    RealPlane k ((e-s*t-w-w⁻¹)*x + (s+t*w⁻¹)*y) ((-s-t*w)*x + s*t*y) := by
  have hti : conj t = -t := by simp [ht]
  have hwi : w⁻¹ = conj w := inv_eq_of_mul_eq_one_right (conj_unit hw)
  unfold RealPlane at hv ⊢
  rw [← ht] at hv ⊢
  simp only [hwi, map_add, map_sub, map_neg, map_mul, he, hti, starRingEnd_self_apply]
  constructor
  · rw [mul_add (r k : ℂ), mul_left_comm (r k : ℂ) _ (conj x),
      mul_left_comm (r k : ℂ) _ (conj y), ← hv.1, ← hv.2]
    linear_combination y * hu
  · rw [mul_add (r k : ℂ), mul_left_comm (r k : ℂ) _ (conj x),
      mul_left_comm (r k : ℂ) _ (conj y), ← hv.1, ← hv.2]
    linear_combination -x * hu

/-- The actual Laurent transfer matrix preserves the real frame (W3). -/
theorem preserves_laurent (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) (he : conj e = e) (hz : ‖z a‖ = 1) :
    Preserves k (laurent z (c0 e s t) (p0 t) (q0 t) a) := by
  have hu : e*t + (1-t^2)*(s-conj s) = 0 := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp (show ‖s‖ ≠ 0 by rw [hs]; exact one_ne_zero))
    linear_combination h - (1-t^2) * conj_unit hs
  intro x y hv
  simpa [laurent, c0, p0, q0, mul_comm t (z a), mul_comm t (z a)⁻¹]
    using preserves_aux hu he ht hz hv

end CriticalAMO.PositiveCycle
