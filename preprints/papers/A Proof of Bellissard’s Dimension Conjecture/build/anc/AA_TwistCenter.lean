module

public import AA_Floquet

/-! # From a twisted periodic Harper eigenvector to a trace center

Start the transfer at a nonzero entry.  This changes the initial
phase but leaves its q-th power unchanged. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Matrix Periodic Harper
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped Real

variable {q : ℕ} {r θ E : ℝ} {ζ : ℂ} {v : ℤ → ℂ}

theorem trace_zero_of_i {D : Mat} {x y : ℂ} (hx : x ≠ 0)
    (hd : D.det = 1) (h₁ : D 0 0 * x + D 0 1 * y = I * x)
    (h₂ : D 1 0 * x + D 1 1 * y = I * y) : D.trace = 0 := by
  rw [det_fin_two] at hd
  rw [trace_fin_two]
  apply mul_right_cancel₀ hx
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (I - D 1 1) * h₁ + D 0 1 * h₂ + x*hd + x*Complex.I_sq

private theorem shift_phase (r θ : ℝ) (j : ℤ) (n : ℕ) :
    (root r) ^ n * ((root r)^j * (Circle.exp (2*π*θ) : ℂ)) =
      (Circle.exp (2*π*((j+(n:ℤ):ℤ)*r+θ)) : ℂ) := by
  rw [show 2*π*((j+(n:ℤ):ℤ)*r+θ) = n*(2*π*r)+(j*(2*π*r)+2*π*θ) by
    push_cast; ring, Circle.exp_add, Circle.exp_add,
    Circle.exp_natCast_mul, Circle.exp_intCast_mul]
  simp [root]

private theorem shift_step (r θ E : ℝ) (j : ℤ) (n : ℕ) :
    step (c0 E 1 0) (p0 0) (q0 0) (root r)
        ((root r)^j * (Circle.exp (2*π*θ):ℂ)) n =
      !![(E:ℂ) - V r θ (j+n), 1; -1, 0] := by
  rw [step_eq, shift_phase]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [c0,p0,q0]
  rw [V]
  push_cast
  rw [Complex.cos, neg_mul, Complex.exp_neg]
  ring

private theorem shift_product {u : ℤ → ℂ} {M : ℕ → Mat} {j : ℤ}
    (hM : ∀ n, M n = !![(E:ℂ) - V r θ (j+n), 1; -1, 0])
    (hu : ∀ i : ℤ, u (i+1) + u (i-1) + V r θ (j+i) * u i = (E:ℂ) * u i)
    (n : ℕ) :
    let D := leftProduct M n
    D.det = 1 ∧ D 0 0 * u 0 + D 0 1 * (-u (-1)) = u n ∧
      D 1 0 * u 0 + D 1 1 * (-u (-1)) = -u (n-1:ℤ) := by
  induction n with
  | zero => simp [leftProduct]
  | succ n ih =>
    obtain ⟨hd,h₁,h₂⟩ := ih
    dsimp only
    rw [leftProduct, hM, det_mul, hd]
    simp [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    constructor
    · linear_combination ((E:ℂ) - V r θ (j+n))*h₁ + h₂ - hu n
    · linear_combination -h₁

theorem center_of_twist (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hθ : (Circle.exp (2*π*θ):ℂ)^q = I) (hζ : ζ^q = I)
    (hp : ∀ i : ℤ, v (i+q) = v i) (hn : ∃ j, v j ≠ 0)
    (hv : ∀ i, ζ * v (i+1) + ζ⁻¹ * v (i-1) + V r θ i * v i = (E:ℂ) * v i) :
    center (root r) q E 1 0 = 0 := by
  obtain ⟨j,hj⟩ := hn
  have hζ' : ζ ≠ 0 := by
    intro he
    rw [he, zero_pow hq.ne'] at hζ
    exact Complex.I_ne_zero hζ.symm
  let u := fun i : ℤ => ζ^i * v (j+i)
  have hu (i : ℤ) : u (i+1) + u (i-1) + V r θ (j+i) * u i = (E:ℂ) * u i := by
    unfold u
    rw [zpow_add₀ hζ', zpow_sub₀ hζ', zpow_one, div_eq_mul_inv, ← add_assoc, ← add_sub_assoc]
    linear_combination ζ^i * hv (j+i)
  have hper (i : ℤ) : u (i+q) = I * u i := by
    unfold u
    rw [← add_assoc, hp, zpow_add₀ hζ', zpow_natCast, hζ]
    ring
  let z := (root r)^j * (Circle.exp (2*π*θ):ℂ)
  have hz : z^q = I := by
    unfold z
    rw [mul_pow, hθ, ← zpow_natCast, ← _root_.zpow_mul, mul_comm j, _root_.zpow_mul, zpow_natCast,
      hη.pow_eq_one, _root_.one_zpow, one_mul]
  let M := step (c0 E 1 0) (p0 0) (q0 0) (root r) z
  obtain ⟨hd,h₁,h₂⟩ := shift_product (M := M) (shift_step r θ E j) hu q
  have ht : (leftProduct M q).trace = 0 := by
    refine trace_zero_of_i (x := u 0) (y := -u (-1)) (by simpa [u] using hj) hd ?_ ?_
    · rw [h₁, ← hper, zero_add]
    · rw [h₂, mul_neg, ← hper, show (q:ℤ)-1 = -1+q by omega]
  have hnz : z ≠ 0 := mul_ne_zero (zpow_ne_zero _ (hη.ne_zero hq.ne')) (Circle.coe_ne_zero _)
  unfold M at ht
  rwa [trace_laurent hq hη hnz, hz, Complex.inv_I, add_neg_cancel, sub_zero] at ht

end CriticalAMO.Chambers
