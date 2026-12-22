module

public import AA_FrameRigidity

/-! # Recovering the surface parameter from a common output -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open Tangent Matrix

def transfer (e s t ξ : ℂ) : Mat :=
  c0 e s t - ξ • p0 t - ξ⁻¹ • q0 t

private theorem extract {a b c : ℂ} (h : ∀ x : ℂ, x ≠ 0 → a - x*b - x⁻¹*c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ := h 1 one_ne_zero
  have h₂ := h (-1) (by norm_num)
  have h₃ := h 2 (by norm_num)
  norm_num at h₁ h₂ h₃
  refine ⟨?_,?_,?_⟩
  · linear_combination h₁ / 2 + h₂ / 2
  · linear_combination h₁ / 2 + h₂ / 6 - 2 * h₃ / 3
  · linear_combination -h₁ + h₂ / 3 + 2 * h₃ / 3

variable {e s t e' s' t' : ℂ} {B J : Mat}

theorem intertwines (h : ∀ ξ, ξ ≠ 0 → transfer e s t ξ * B = B * transfer e' s' t' ξ) :
    c0 e s t * B = B * c0 e' s' t' ∧ p0 t * B = B * p0 t' ∧ q0 t * B = B * q0 t' := by
  have hc (i j : Fin 2) := extract
    (a := (c0 e s t * B - B * c0 e' s' t') i j)
    (b := (p0 t * B - B * p0 t') i j)
    (c := (q0 t * B - B * q0 t') i j)
    (by
      intro x hx
      have he := congrArg (fun A : Mat => A i j) (h x hx)
      simp only [transfer, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
        Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at he ⊢
      linear_combination he)
  exact ⟨Matrix.ext fun i j => sub_eq_zero.mp (hc i j).1,
    Matrix.ext fun i j => sub_eq_zero.mp (hc i j).2.1,
    Matrix.ext fun i j => sub_eq_zero.mp (hc i j).2.2⟩

theorem readout (e s t : ℂ) :
    (c0 e s t).trace = e ∧ (p0 t * q0 t).trace = 1-t^2 ∧
    (c0 e s t * p0 t * q0 t).trace = e + (1-t^2) * (s*t) := by
  simp [trace_fin_two, c0, p0, q0]
  constructor <;> ring

private theorem trace_intertwine {A A' : Mat} (hl : J * B = 1) (hr : B * J = 1)
    (h : A * B = B * A') : A.trace = A'.trace := by
  calc
    _ = ((A * B) * J).trace := by rw [mul_assoc,hr,mul_one]
    _ = _ := by rw [h,trace_mul_comm,← mul_assoc,hl,one_mul]

theorem recover (ht : 1-t^2 ≠ 0) (hl : J * B = 1) (hr : B * J = 1)
    (h : ∀ ξ, ξ ≠ 0 → transfer e s t ξ * B = B * transfer e' s' t' ξ) :
    e = e' ∧ s*t = s'*t' := by
  obtain ⟨hc,hp,hq⟩ := intertwines h
  have hd : p0 t * q0 t * B = B * (p0 t' * q0 t') := by
    rw [mul_assoc,hq,← mul_assoc,hp,mul_assoc]
  have h3 : c0 e s t * p0 t * q0 t * B = B * (c0 e' s' t' * p0 t' * q0 t') := by
    rw [mul_assoc (c0 _ _ _),mul_assoc,hd,← mul_assoc,hc]
    simp only [mul_assoc]
  have he := trace_intertwine hl hr hc
  have h1 := trace_intertwine hl hr hd
  have h2 := trace_intertwine hl hr h3
  obtain ⟨r₁,r₂,r₃⟩ := readout e s t
  obtain ⟨r₄,r₅,r₆⟩ := readout e' s' t'
  rw [r₁,r₄] at he
  rw [r₂,r₅] at h1
  rw [r₃,r₆,← he,← h1] at h2
  exact ⟨he,mul_left_cancel₀ ht (add_left_cancel h2)⟩

open scoped Real

/-- The phase ranges over ℂ* on the universal cover, including the
three samples used in the coefficient recovery. -/
theorem common_output {R : ℝ} {h : ℂ} {A B C J P : ℂ → Mat} {L : Mat}
    (ht : 1-t^2 ≠ 0) (hl : L * C 0 = 1) (hr : C 0 * L = 1)
    (hB : ∀ z, B z * J z = 1)
    (hC : ∀ z, A z = C z * B z)
    (hA₁ : ∀ z, A (z+1) = A z * P z)
    (hB₁ : ∀ z, B (z+1) = B z * P z)
    (hA₂ : ∀ z, A (z+h) = transfer e s t (Complex.exp (2 * π * z * Complex.I)) * A z)
    (hB₂ : ∀ z, B (z+h) = transfer e' s' t' (Complex.exp (2 * π * z * Complex.I)) * B z)
    (hd : ∀ i j, Differentiable ℂ (fun z => C z i j))
    (top : Cap C {z | R ≤ z.im}) (bot : Cap C {z | z.im ≤ -R}) :
    e = e' ∧ s*t = s'*t' := by
  apply recover ht hl hr
  intro ξ hξ
  let z := Complex.log ξ / (2 * π * Complex.I)
  have hz : 2 * (π : ℂ) * z * Complex.I = Complex.log ξ := by
    dsimp [z]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
  have hh := compare_inputs hB hC hA₁ hB₁ hA₂ hB₂ hd top bot z
  simpa only [hz,Complex.exp_log hξ] using hh

end CriticalAMO.Frame
