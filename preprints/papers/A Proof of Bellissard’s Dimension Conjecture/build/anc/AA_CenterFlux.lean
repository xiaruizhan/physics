module

public import AA_Chambers
public import AA_AngleChart
public import AA_PositiveCycle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Location of all complex roots of the center trace

A determinant-one period matrix with trace zero squares to minus the
identity. Thus a real quadratic current cannot increase strictly over a
period. The argument is entirely in the original two-dimensional frame.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Matrix Periodic RotationJet
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped ComplexConjugate

variable {q : ℕ} {k r : ℝ} {e s t z : ℂ}

theorem neg_square {D : Mat} (hd : D.det = 1) (ht : D.trace = 0) :
    D * D = -1 := by
  rw [trace_fin_two] at ht
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination D 0 0 * ht - hd
  · linear_combination D 0 1 * ht
  · linear_combination D 1 0 * ht
  · linear_combination D 1 1 * ht - hd

theorem flux_zero {M : ℕ → Mat} (hq : 0 < q)
    (hd : (leftProduct M q).det = 1) (ht : (leftProduct M q).trace = 0)
    (d : ℝ) (J : ℂ → ℂ → ℝ) (hneg : ∀ x y, J (-x) (-y) = J x y)
    (hstep : ∀ i < q, ∀ x y, ∃ w : ℝ, 0 ≤ w ∧ (x ≠ 0 → 0 < w) ∧
      J (M i 0 0 * x + M i 0 1 * y) (M i 1 0 * x + M i 1 1 * y) - J x y = d*w) :
    d = 0 := by
  by_contra hne
  let f := fun B : Mat => d * J (B 0 0) (B 1 0)
  have hs (i : ℕ) (hi : i < q) (B : Mat) :
      f B ≤ f (M i * B) ∧ (B 0 0 ≠ 0 → f B < f (M i * B)) := by
    obtain ⟨w, hw, hw', he⟩ := hstep i hi (B 0 0) (B 1 0)
    have hF : f (M i * B) - f B = d^2 * w := by
      simp only [f, Matrix.mul_apply, Fin.sum_univ_two, ← mul_sub, he]
      ring
    exact ⟨sub_nonneg.mp (hF.symm ▸ mul_nonneg (sq_nonneg _) hw), fun h =>
      sub_pos.mp (hF.symm ▸ mul_pos (sq_pos_of_ne_zero hne) (hw' h))⟩
  have hm (B : Mat) (j : ℕ) (hj : j ≤ q) :
      f B ≤ f (leftProduct M j * B) ∧
      (0 < j → B 0 0 ≠ 0 → f B < f (leftProduct M j * B)) := by
    induction j with
    | zero => simp [leftProduct]
    | succ i ih =>
      rw [leftProduct, mul_assoc]
      obtain ⟨h₁, h₂⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨h₃, h₄⟩ := hs i hj (leftProduct M i * B)
      refine ⟨h₁.trans h₃, fun _ hn => ?_⟩
      rcases i.eq_zero_or_pos with rfl | hi
      · simpa [leftProduct] using (hs 0 hq B).2 hn
      · exact (h₂ hi hn).trans_le h₃
  have h₁ := (hm 1 q le_rfl).2 hq (by simp)
  have h₂ := (hm (leftProduct M q) q le_rfl).1
  rw [mul_one] at h₁
  rw [neg_square hd ht] at h₂
  have hn : f (-1) = f 1 := by simp only [f, Matrix.neg_apply, hneg]
  exact h₁.not_ge (h₂.trans_eq hn)

/-- For a complex energy and parameter the shifted Laurent factors
still correspond exactly to the prescribed q phases. -/
def factors (e s t : ℂ) (p : ℕ → Circle) : ℕ → Mat :=
  ConePairing.laurent RotationJet.z (c0 e s t) (p0 t) (q0 t) ∘ p

theorem factors_det (h : e*s*t+(1-t^2)*(s^2-1) = 0)
    (p : ℕ → Circle) (q : ℕ) : (leftProduct (factors e s t p) q).det = 1 := by
  induction q with
  | zero => simp [leftProduct]
  | succ n ih =>
    rw [leftProduct, det_mul, ih, mul_one]
    exact PositiveCycle.det_laurent (z := RotationJet.z) (a := p n) h (Circle.coe_ne_zero _)

theorem factors_trace (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (e s t : ℂ) :
    (leftProduct (factors e s t (phases r (centerPhase q))) q).trace =
      center (root r) q e s t := by
  have hf : factors e s t (phases r (centerPhase q)) =
      step (c0 e s t) (p0 t) (q0 t) (root r) (centerPhase q) := by
    ext j : 1
    simp [factors, ConePairing.laurent, RotationJet.z, step_eq, phases, root]
  rw [hf, trace_laurent hq hη (Circle.coe_ne_zero _), centerPhase_pow hq,
    Complex.inv_I, add_neg_cancel, sub_zero]

open Complex (normSq)

def current (R : ℝ) (t x y : ℂ) : ℝ := normSq (x-t*y) - R * normSq x

private theorem current_swap {R : ℝ} (hR : (R:ℂ) = 1-t^2) (ht : conj t = -t)
    (x y : ℂ) : current R t x y = R * normSq y - normSq (t*x-y) := by
  apply Complex.ofReal_injective
  unfold current
  push_cast
  simp only [← Complex.mul_conj, map_sub, map_mul, ht, hR]
  ring

private theorem norm_identity {R : ℝ} (hR : (R:ℂ) = 1-t^2) (ht : conj t = -t)
    (w u : ℂ) : normSq (R*w - t*u) + normSq u = R * (normSq (-u-t*w) + normSq w) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj, map_sub, map_mul, map_neg, Complex.conj_ofReal, ht]
  rw [hR]
  ring

/-- The flux difference has a fixed sign if s is not on the unit circle. -/
theorem current_step {R : ℝ} (hR : (R:ℂ) = 1-t^2) (ht : conj t = -t)
    (h : e*s*t+(1-t^2)*(s^2-1) = 0) (hz : ‖z‖ = 1) (x y : ℂ) :
    let a := (e-s*t-z-z⁻¹)*x + (s+t*z⁻¹)*y
    let b := (-s-t*z)*x + s*t*y
    normSq s * current R t a b - normSq s * current R t x y =
      R * (normSq s - 1) * (normSq b + normSq x) := by
  intro a b
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have hb : b = -(s*(x-t*y))-t*(z*x) := by unfold b; ring
  have hv : s*z*(t*a-b) = (R:ℂ)*(z*x) - t*(s*(x-t*y)) := by
    unfold a b
    rw [hR]
    linear_combination z*x*h - s*t*(x-t*y)*mul_inv_cancel₀ hn
  have hi := norm_identity hR ht (z*x) (s*(x-t*y))
  have hz' : normSq z = 1 := by rw [← Complex.sq_norm, hz, one_pow]
  rw [← hv, ← hb, Complex.normSq_mul, Complex.normSq_mul s z,
    Complex.normSq_mul s (x-t*y), Complex.normSq_mul z x, hz'] at hi
  rw [current_swap hR ht a, current]
  linear_combination -hi

theorem center_unit (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hz : center (root r) q e s (I*k) = 0) : ‖s‖ = 1 := by
  let t : ℂ := I*k
  let R : ℝ := 1+k^2
  have hR : (R:ℂ) = 1-t^2 := by simp [R, t, mul_pow]
  have hr : 0 < R := by unfold R; positivity
  have ht : conj t = -t := by simp [t]
  let p := phases r (centerPhase q)
  let J := fun x y => normSq s * current R t x y
  have hneg (x y : ℂ) : J (-x) (-y) = J x y := by
    unfold J current
    rw [show -x-t*(-y) = -(x-t*y) by ring]
    simp only [Complex.normSq_neg]
  have hh : R*(normSq s - 1) = 0 := by
    refine flux_zero hq (factors_det h p q) ((factors_trace hq hη _ _ _).trans hz)
      _ J hneg ?_
    intro i _ x y
    let b := (-s-t*(p i:ℂ))*x + s*t*y
    refine ⟨normSq b + normSq x, add_nonneg (Complex.normSq_nonneg _)
      (Complex.normSq_nonneg _), fun hx =>
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hx), ?_⟩
    simpa [J, factors, ConePairing.laurent, RotationJet.z, c0, p0, q0, b, t,
      mul_comm (I*(k:ℂ)) (p i:ℂ), mul_comm (I*(k:ℂ)) (p i:ℂ)⁻¹]
      using current_step hR ht h (Circle.norm_coe (p i)) x y
  have hs := (mul_eq_zero.mp hh).resolve_left hr.ne'
  rw [← Complex.sq_norm] at hs
  nlinarith [norm_nonneg s]

theorem center_angle (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hk : k ≠ 0) (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hz : center (root r) q e s (I*k) = 0) :
    ∃ x : ℝ, Angle.phase x = s ∧ (Angle.energy x k : ℂ) = e := by
  have hu := center_unit hq hη h hz
  have hs : Angle.phase s.arg = s := by
    simpa [Angle.phase, Circle.coe_exp, hu] using Complex.norm_mul_exp_arg_mul_I s
  refine ⟨s.arg, hs, ?_⟩
  have h1 := (Angle.surface hk s.arg).2
  change (Angle.energy s.arg k:ℂ)*Angle.phase s.arg*(I*k) +
    (1-(I*k)^2)*(Angle.phase s.arg^2-1) = 0 at h1
  rw [hs] at h1
  apply mul_right_cancel₀ (mul_ne_zero (show s ≠ 0 by rw [← hs]; exact Angle.phase_ne _)
    (show I*(k:ℂ) ≠ 0 by simp [hk]))
  linear_combination h1 - h

private theorem harper_step (hs : s^2 = 1) (hz : ‖z‖ = 1) (e x y : ℂ) :
    (s * ((e-z-z⁻¹)*x+s*y) * conj (-s*x)).im - (s*x*conj y).im =
      -e.im * normSq x := by
  have hr : conj s = s := by
    rcases sq_eq_one_iff.mp hs with h | h <;> simp [h]
  have hw : z⁻¹ = conj z := by
    apply inv_eq_of_mul_eq_one_right
    rw [Complex.mul_conj', hz]
    simp
  have h : s * ((e-z-z⁻¹)*x+s*y) * conj (-s*x) =
      -(e-z-z⁻¹)*(normSq x:ℂ) - conj (s*x*conj y) := by
    simp only [map_mul, map_neg, hr, ← Complex.mul_conj, starRingEnd_self_apply]
    linear_combination -((e-z-z⁻¹)*x+s*y) * conj x * hs
  rw [h, hw]
  simp only [Complex.sub_im, Complex.mul_im, Complex.conj_im, Complex.neg_im,
    Complex.ofReal_im, Complex.ofReal_re]
  ring

/-- No nonreal energy can be a Harper center, for either sign of s. -/
theorem center_harper_real (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hs : s^2 = 1) (hz : center (root r) q e s 0 = 0) : (e.re : ℂ) = e := by
  let p := phases r (centerPhase q)
  have h : e*s*0+(1-(0:ℂ)^2)*(s^2-1) = 0 := by simp [hs]
  let J := fun x y : ℂ => (s*x*conj y).im
  have hneg (x y : ℂ) : J (-x) (-y) = J x y := by
    simp only [J, map_neg, mul_neg, neg_neg, neg_mul]
  have hh : -e.im = 0 := by
    refine flux_zero hq (factors_det h p q) ((factors_trace hq hη _ _ _).trans hz)
      _ J hneg ?_
    intro i _ x y
    refine ⟨normSq x, Complex.normSq_nonneg _, Complex.normSq_pos.mpr, ?_⟩
    simpa [J, factors, ConePairing.laurent, RotationJet.z, c0, p0, q0, -Complex.mul_im]
      using harper_step hs (Circle.norm_coe (p i)) e x y
  exact Complex.ext rfl (by simp [neg_eq_zero.mp hh])

end CriticalAMO.Chambers
