module

public import AA_Chambers
public import AA_AngleChart
public import AA_CycleLaw

/-! # Horizontal simplicity of all real periodic centers

At a trace-zero product the positive initial condition is a nonzero
multiple of that product and is therefore invertible. On the Harper
slice this rules out the rank-one equality case as well. No irrational
rotation hypothesis or spectral multiplicity assertion is needed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers

open Matrix Periodic PositiveCycle ConePositive RotationJet
open Tangent (Mat c0 p0 q0 horizontal paramJet)
open ConeBridge (eval inverse_products)
open Complex (I)

variable {q : ℕ} {e k r u : ℝ} {s : ℂ} {A : Mat}

private def signWeight (s : ℂ) (k : ℝ) : ℂ :=
  if k = 0 then -s⁻¹ else k

private theorem inverse_at (x : Circle) :
    N e s k x = invAt e s (I*k) x := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, ConeBridge.inverse, ConePairing.laurent, c0, p0, q0, trace_fin_two,
      invAt, z] <;> ring

private theorem positive_step (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hA : Positive k A) (hd : A.det ≠ 0) (x : Circle) :
    0 < (signWeight s k *
      (A * (N e s k x * eval z (horizontal e s (I*k)) x)).trace).re := by
  rw [inverse_at]
  by_cases hk : k = 0
  · subst k
    have hne : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
    have he : (A * (invAt e s 0 x * eval z (horizontal e s 0) x)).trace = s * A 0 1 := by
      simp [eval, horizontal, paramJet, ConePairing.laurent, invAt, trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two]
      ring
    simp only [signWeight, ite_true, Complex.ofReal_zero, mul_zero, he, neg_mul,
      inv_mul_cancel_left₀ hne]
    obtain ⟨hp, h0⟩ := harper_sign hA
    refine hp.lt_of_ne fun hh => hd ?_
    obtain ⟨h₀, h₁, -⟩ := h0 hh.symm
    rw [Matrix.det_fin_two, h₀, h₁, zero_mul, zero_mul, sub_zero]
  · have ht : I*(k:ℂ) ≠ 0 := by simp [hk]
    have he : eval z (horizontal e s (I*k)) x = ConePositive.deriv e s (I*k) := by
      simp [eval, horizontal, ht, paramJet, ConePairing.laurent, ConePositive.deriv]
    rw [he, signWeight, ite_eq_right hk]
    obtain ⟨hp, h0⟩ := positive_sign hk hs (Circle.norm_coe x) rfl hS hA
    exact hp.lt_of_ne fun hh => hd (by rw [h0 hh.symm, Matrix.det_zero])

private theorem transport_det {M N W D E V : ℕ → Mat}
    (c : Cycle q M N W D E V) (hA : A.det ≠ 0) (i : ℕ) (hi : i < q) :
    (transport D E A i).det ≠ 0 := by
  have he := congrArg Matrix.det (c.left i hi.le)
  rw [det_mul, det_one] at he
  rw [transport, det_mul, det_mul, mul_comm (D i).det A.det, mul_assoc,
    mul_comm (D i).det (E i).det, he, mul_one]
  exact hA

/-- Horizontal variation is transverse to trace zero, even for a
finite sequence of phases not assumed to be a rotation orbit. -/
theorem horizontal_variation_ne (hq : 0 < q) (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (p : ℕ → Circle)
    (htr : (leftProduct (F e s k ∘ p) q).trace = 0) :
    (firstVariation (F e s k ∘ p) (eval z (horizontal e s (I*k)) ∘ p) q).trace ≠ 0 := by
  intro hv
  let M := F e s k ∘ p
  let G := N e s k ∘ p
  let W := eval z (horizontal e s (I*k)) ∘ p
  let D := leftProduct M
  let E := inverseProduct G
  have c : Cycle q M G W D E (firstVariation M W) :=
    ⟨fun i _ => (inverse_products (z := z) (x := p i) hS (Circle.coe_ne_zero _)).1,
      rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, hv⟩
  have hp (i : ℕ) (_ : i < q) : Preserves k (M i) :=
    preserves_laurent (z := z) (a := p i) hs rfl hS (by simp) (Circle.norm_coe _)
  have hd (i : ℕ) (_ : i < q) : (M i).det = 1 :=
    det_laurent (z := z) (a := p i) hS (Circle.coe_ne_zero _)
  obtain ⟨hpD, hdD⟩ := c.preserves hp hd q le_rfl
  obtain ⟨a, ha, hpos, -⟩ := cycle_initial hpD hdD htr
  let B := a • D q
  have hB : B.det ≠ 0 := by simp [B, hdD, ha]
  have hi (i : ℕ) (hi : i < q) :
      0 < (signWeight s k * (transport D E B i * (G i * W i)).trace).re := by
    obtain ⟨h₁, h₂⟩ := c.preserves hp hd i hi.le
    exact positive_step hs hS (positive_conj h₁ h₂ (c.left i hi.le) hpos)
      (transport_det c hB i hi) (p i)
  have ht := Finset.sum_pos (s := Finset.range q) (fun i hj => hi i (Finset.mem_range.mp hj))
    ⟨0, Finset.mem_range.mpr hq⟩
  rw [← Complex.re_sum, ← Finset.mul_sum, c.sum_zero (A := B) (a := a) rfl,
    mul_zero, Complex.zero_re] at ht
  exact lt_irrefl _ ht

/-- A real curve with the horizontal first jet has a nonzero derivative
of the center trace at every center. It need only lie on the real
surface at the base point. -/
theorem center_simple {E : ℝ → ℝ} {S : ℝ → ℂ} {de ds : ℂ}
    (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hs : ‖S u‖ = 1)
    (hS : E u*S u*(I*k)+(1-(I*k)^2)*(S u^2-1) = 0)
    (he : HasDerivAt (fun x => (E x : ℂ)) de u) (hd : HasDerivAt S ds u)
    (hj : paramJet (S u) (I*k) de ds 0 = horizontal (E u) (S u) (I*k))
    (hz : center (root r) q (E u) (S u) (I*k) = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun x => center (root r) q (E x) (S x) (I*k)) d u := by
  let p := phases r (centerPhase q)
  let M := fun x => F (E x) (S x) k ∘ p
  let W := eval z (horizontal (E u) (S u) (I*k)) ∘ p
  have htr : (leftProduct (M u) q).trace = 0 :=
    (trace_center hq hη _ _ _).trans hz
  refine ⟨_, horizontal_variation_ne hq hs hS p htr, ?_⟩
  have hW (i : ℕ) (_ : i < q) (a b : Fin 2) :
      HasDerivAt (fun x => M x i a b) (W i a b) u := by
    unfold W
    rw [← hj]
    exact hasDerivAt_laurent z (p i) he hd (hasDerivAt_const u (I*(k:ℂ))) a b
  have hD := (leftProduct_derivative hW).trace
  simpa only [M, W, p, trace_center hq hη] using hD

theorem center_simple_harper (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hs : ‖s‖ = 1) (hs' : s^2 = 1) (hz : center (root r) q e s 0 = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun x : ℝ => center (root r) q x s 0) d e := by
  have h := center_simple (E := fun x => x) (S := fun _ => s) (k := 0) (u := e)
    hq hη hs (by simp [hs']) (hasDerivAt_id' e).ofReal_comp (hasDerivAt_const e s)
    (by simp [horizontal]) (by simpa using hz)
  simpa using h

private theorem angle_horizontal (hk : k ≠ 0) (u : ℝ) :
    ∃ de : ℂ, HasDerivAt (fun x => (Angle.energy x k : ℂ)) de u ∧
      paramJet (Angle.phase u) (I*k) de (I * Angle.phase u) 0 =
        horizontal (Angle.energy u k) (Angle.phase u) (I*k) := by
  have hs : HasDerivAt Angle.phase (I * Angle.phase u) u := by
    simpa [Angle.ds] using! Angle.phase_deriv (hasDerivAt_id' u)
  have hde : DifferentiableAt ℝ (fun x => Angle.energy x k) u := by
    unfold Angle.energy
    fun_prop (disch := assumption)
  have he := hde.hasDerivAt.ofReal_comp
  have heq := ((he.mul hs).mul_const (I*k)).add
    (((hs.pow 2).sub_const 1).const_mul (1-(I*(k:ℂ))^2))
  have h0 := heq.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (Angle.surface hk x).2))
  refine ⟨_, he, ?_⟩
  have ht : I*(k:ℂ) ≠ 0 := by simp [hk]
  rw [horizontal, ite_eq_right ht]
  congr 1
  rw [eq_div_iff (mul_ne_zero (Angle.phase_ne u) ht)]
  linear_combination h0

theorem center_simple_angle (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hk : k ≠ 0) (hz : center (root r) q (Angle.energy u k) (Angle.phase u) (I*k) = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt
      (fun x => center (root r) q (Angle.energy x k) (Angle.phase x) (I*k)) d u := by
  obtain ⟨de, he, hj⟩ := angle_horizontal hk u
  have hs : HasDerivAt Angle.phase (I * Angle.phase u) u := by
    simpa [Angle.ds] using! Angle.phase_deriv (hasDerivAt_id' u)
  exact center_simple (E := fun x => Angle.energy x k) (S := Angle.phase) hq hη
    (Angle.surface hk u).1 (Angle.surface hk u).2 he hs hj hz

end CriticalAMO.Chambers
