module

public import AA_CenterSimple

/-! # Reality and non-scalar period products at the real centers -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers

open Matrix Periodic RotationJet
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped ComplexConjugate

variable {q : ℕ} {e k r u : ℝ} {s : ℂ}

private def realStructure (k : ℝ) : Mat := !![1, I*k; I*k, 1]

private theorem step_real (hs : ‖s‖ = 1)
    (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (x : Circle) :
    F e s k x * realStructure k = realStructure k * (F e s k x).map (starRingEnd ℂ) := by
  have hs' : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have h1 : s * conj s = 1 := by rw [Complex.mul_conj', hs]; simp
  have h2 : e*(I*(k:ℂ)) + (1-(I*k)^2)*(s-conj s) = 0 := by
    apply mul_left_cancel₀ hs'
    linear_combination h - (1-(I*k)^2) * h1
  have hz : conj (x : ℂ) = (x : ℂ)⁻¹ := by
    symm
    apply inv_eq_of_mul_eq_one_right
    simp [Complex.mul_conj']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [realStructure, F, ConePairing.laurent, c0, p0, q0, z, Matrix.mul_apply,
      Fin.sum_univ_two, hz]
  all_goals first | linear_combination h2 | linear_combination -h2 | ring

theorem trace_real (hs : ‖s‖ = 1)
    (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (p : ℕ → Circle) (q : ℕ) :
    conj (leftProduct (F e s k ∘ p) q).trace = (leftProduct (F e s k ∘ p) q).trace := by
  let D := leftProduct (F e s k ∘ p)
  have hD (n : ℕ) : D n * realStructure k = realStructure k * (D n).map (starRingEnd ℂ) := by
    induction n with
    | zero =>
      have h1 : (1 : Mat).map (starRingEnd ℂ) = 1 := by
        ext i j
        simp [Matrix.one_apply]
      simp [D, leftProduct, h1]
    | succ n ih =>
      change F e s k (p n) * D n * _ = _ * (F e s k (p n) * D n).map _
      rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, step_real hs h, Matrix.mul_assoc, Matrix.map_mul]
  have he : realStructure k * realStructure (-k) = (1+(k : ℂ)^2) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realStructure, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination -(k:ℂ)^2 * Complex.I_sq
  have he' : realStructure (-k) * realStructure k = (1+(k : ℂ)^2) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [realStructure, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals linear_combination -(k:ℂ)^2 * Complex.I_sq
  have hn : 1+(k:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+k^2 ≠ 0 by positivity)
  have ht := congrArg (fun M : Mat => (M * realStructure (-k)).trace) (hD q)
  rw [Matrix.mul_assoc, he, trace_mul_cycle, he', mul_smul_comm,
    smul_mul_assoc, one_mul, mul_one, Matrix.trace_smul, Matrix.trace_smul] at ht
  rw [AddMonoidHom.map_trace]
  exact (mul_left_cancel₀ hn ht).symm

theorem center_real (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hs : ‖s‖ = 1)
    (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) :
    conj (center (root r) q e s (I*k)) = center (root r) q e s (I*k) := by
  rw [← trace_center hq hη]
  exact trace_real hs h _ _

theorem det_period (h : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (p : ℕ → Circle) (q : ℕ) : (leftProduct (F e s k ∘ p) q).det = 1 := by
  induction q with
  | zero => simp [leftProduct]
  | succ n ih =>
    rw [leftProduct, Matrix.det_mul, ih, mul_one]
    exact PositiveCycle.det_laurent (z := z) (a := p n) h (Circle.coe_ne_zero _)

private theorem nonscalar {M : ℝ → Mat} {V : Mat} {d : ℂ}
    (hM : EntryDerivative M V u) (ht : HasDerivAt (fun x => (M x).trace) d u)
    (hd : d ≠ 0) (hm : ∀ x, (M x).det = 1) (c : ℂ) : M u ≠ c • (1 : Mat) := by
  intro he
  have hc : c ≠ 0 := by
    intro hz
    have hu := hm u
    rw [he, hz, zero_smul, Matrix.det_zero] at hu
    exact zero_ne_one hu
  have hs := ((hM 0 0).mul (hM 1 1)).sub ((hM 0 1).mul (hM 1 0))
  have hdet := hs.unique ((hasDerivAt_const u (1:ℂ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => (Matrix.det_fin_two _).symm.trans (hm x)))
  apply hd
  rw [ht.unique hM.trace, trace_fin_two]
  apply mul_left_cancel₀ hc
  simp [he] at hdet
  linear_combination hdet

/-- All phases share the same horizontal derivative of the trace.
An SL₂ product proportional to the identity would have zero derivative. -/
theorem period_not_scalar {E : ℝ → ℝ} {S : ℝ → ℂ} {d : ℂ}
    (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (h : ∀ x, E x*S x*(I*k)+(1-(I*k)^2)*(S x^2-1) = 0)
    (he : DifferentiableAt ℝ E u) (hs : DifferentiableAt ℝ S u)
    (hD : HasDerivAt (fun x => center (root r) q (E x) (S x) (I*k)) d u)
    (hd : d ≠ 0) (x : Circle) (c : ℂ) :
    leftProduct (F (E u) (S u) k ∘ phases r x) q ≠ c • (1 : Mat) := by
  let M := fun v => F (E v) (S v) k ∘ phases r x
  let W := ConeBridge.eval z
    (Tangent.paramJet (S u) (I*k) (deriv E u : ℝ) (deriv S u) 0) ∘ phases r x
  have hW (j : ℕ) (_ : j < q) (i l : Fin 2) :
      HasDerivAt (fun v => M v j i l) (W j i l) u :=
    hasDerivAt_laurent z (phases r x j) he.hasDerivAt.ofReal_comp hs.hasDerivAt
      (hasDerivAt_const u (I*(k:ℂ))) i l
  refine nonscalar (leftProduct_derivative hW) ?_ hd (fun v => det_period (h v) _ _) c
  simpa only [M, trace_F hq hη] using hD.sub_const ((x:ℂ)^q + ((x:ℂ)^q)⁻¹)

theorem center_nonscalar_harper (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hs : ‖s‖ = 1) (hs' : s^2 = 1) (hz : center (root r) q e s 0 = 0)
    (x : Circle) (c : ℂ) :
    leftProduct (F e s 0 ∘ phases r x) q ≠ c • (1 : Mat) := by
  obtain ⟨d, hd, hD⟩ := center_simple_harper hq hη hs hs' hz
  exact period_not_scalar (E := fun v => v) (S := fun _ => s) (k := 0) (u := e)
    hq hη (by simp [hs']) differentiableAt_id (differentiableAt_const _)
    (by simpa using hD) hd x c

theorem center_nonscalar_angle (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hk : k ≠ 0) (hz : center (root r) q (Angle.energy u k) (Angle.phase u) (I*k) = 0)
    (x : Circle) (c : ℂ) :
    leftProduct (F (Angle.energy u k) (Angle.phase u) k ∘ phases r x) q ≠ c • (1 : Mat) := by
  obtain ⟨d, hd, hD⟩ := center_simple_angle hq hη hk hz
  refine period_not_scalar (E := fun v => Angle.energy v k) (S := Angle.phase)
    hq hη (fun v => (Angle.surface hk v).2) ?_ ?_ hD hd x c
  · unfold Angle.energy
    fun_prop (disch := assumption)
  · exact (Angle.phase_deriv (hasDerivAt_id' u)).differentiableAt

end CriticalAMO.Chambers
