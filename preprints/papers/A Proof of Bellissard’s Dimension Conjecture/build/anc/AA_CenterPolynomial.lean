module

public import AA_Chambers
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # Polynomial degree and extreme coefficients of the center equations

For the angle equation the polynomial variable is s, not its square.
Each transfer is multiplied by s*t before taking the product. Both
extreme coefficients are retained, excluding a spurious root at zero.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Matrix Periodic Polynomial
open Tangent (Mat c0 p0 q0)

variable {n m q : ℕ} {f g : ℂ → ℂ} {x y η : ℂ}

/-- The coefficient at the declared bound is allowed to be zero. -/
private def Lead (n : ℕ) (f : ℂ → ℂ) (x : ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ n ∧ p.coeff n = x ∧ ∀ z, p.eval z = f z

private theorem Lead.add (hf : Lead n f x) (hg : Lead n g y) :
    Lead n (fun z => f z + g z) (x+y) := by
  obtain ⟨p, hp, hp', he⟩ := hf
  obtain ⟨r, hr, hr', hrz⟩ := hg
  exact ⟨p+r, (natDegree_add_le p r).trans (max_le hp hr), by rw [coeff_add, hp', hr'],
    fun z => by rw [eval_add, he, hrz]⟩

private theorem Lead.mul (hf : Lead n f x) (hg : Lead m g y) :
    Lead (n+m) (fun z => f z * g z) (x*y) := by
  obtain ⟨p, hp, hp', he⟩ := hf
  obtain ⟨r, hr, hr', hrz⟩ := hg
  exact ⟨p*r, natDegree_mul_le.trans (Nat.add_le_add hp hr),
    by rw [coeff_mul_add_eq_of_natDegree_le hp hr, hp', hr'],
    fun z => by rw [eval_mul, he, hrz]⟩

private theorem Lead.raise (hf : Lead n f x) (hn : n < m) : Lead m f 0 := by
  obtain ⟨p, hp, -, he⟩ := hf
  exact ⟨p, hp.trans hn.le, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn), he⟩

private theorem Lead.exact_degree (hf : Lead n f x) (hx : x ≠ 0) :
    ∃ p : ℂ[X], p.natDegree = n ∧ p.leadingCoeff = x ∧ ∀ z, p.eval z = f z := by
  obtain ⟨p, hp, hp', he⟩ := hf
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hp (hp'.trans_ne hx)
  exact ⟨p, hd, by rwa [leadingCoeff, hd], he⟩

private theorem lead_const (x : ℂ) : Lead 0 (fun _ => x) x :=
  ⟨C x, by simp, by simp, fun _ => by simp⟩

private theorem lead_X : Lead 1 (fun z => z) 1 :=
  ⟨X, by simp, by simp, fun _ => by simp⟩

private theorem lead_linear (x y : ℂ) : Lead 1 (fun z => z*x+y) x := by
  simpa using (lead_X.mul (lead_const x)).add ((lead_const y).raise (by decide : 0 < 1))

private theorem lead_quadratic (x y w : ℂ) : Lead 2 (fun z => z^2*x+(z*y+w)) x := by
  simpa [sq] using ((lead_X.mul lead_X).mul (lead_const x)).add
    ((lead_linear y w).raise (by decide : 1 < 2))

private def MatLead (n : ℕ) (F : ℂ → Mat) (A : Mat) : Prop :=
  ∀ i j, Lead n (fun z => F z i j) (A i j)

private theorem MatLead.mul {F G : ℂ → Mat} {A B : Mat}
    (hF : MatLead n F A) (hG : MatLead m G B) :
    MatLead (n+m) (fun z => F z * G z) (A*B) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hF i 0).mul (hG 0 j)).add ((hF i 1).mul (hG 1 j))

private theorem lead_product {F : ℂ → ℕ → Mat} {A : Mat}
    (hF : ∀ j, MatLead n (fun z => F z j) A) (q : ℕ) :
    MatLead (n*q) (fun z => leftProduct (F z) q) (A^q) := by
  induction q with
  | zero =>
    rw [Nat.mul_zero, pow_zero]
    exact fun i j => lead_const ((1 : Mat) i j)
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm, pow_succ']
    exact (hF q).mul ih

private theorem lead_trace {F : ℂ → ℕ → Mat} {A : Mat}
    (hF : ∀ j, MatLead n (fun z => F z j) A) (q : ℕ) :
    Lead (n*q) (fun z => (leftProduct (F z) q).trace) (A^q).trace := by
  have h := lead_product hF q
  simp only [trace_fin_two]
  exact (h 0 0).add (h 1 1)

private theorem power_trace {A : Mat} (h : A * A = A.trace • A) (hq : 0 < q) :
    (A^q).trace = A.trace^q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hp (m : ℕ) : A^(m+1) = (A.trace^m) • A := by
    induction m with
    | zero => simp
    | succ i ih =>
      rw [pow_succ _ (i+1), ih, smul_mul_assoc, h, smul_smul, pow_succ]
  rw [hp, trace_smul, smul_eq_mul, pow_succ]

private theorem anchor (hq : 0 < q) (hη : IsPrimitiveRoot η q) (e s t : ℂ) :
    (leftProduct (step (c0 e s t) (p0 t) (q0 t) η (centerPhase q)) q).trace =
      center η q e s t := by
  rw [trace_laurent hq hη (Circle.coe_ne_zero _), centerPhase_pow hq,
    Complex.inv_I, add_neg_cancel, sub_zero]

theorem harper_polynomial (hq : 0 < q) (hη : IsPrimitiveRoot η q) (s : ℂ) :
    ∃ p : ℂ[X], p.natDegree = q ∧ p.Monic ∧ ∀ e, p.eval e = center η q e s 0 := by
  let F := fun e => step (c0 e s 0) (p0 0) (q0 0) η (centerPhase q)
  have hf (j : ℕ) : MatLead 1 (fun e => F e j) (p0 0) := by
    have he (e : ℂ) : F e j = e • p0 0 + F 0 j := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [F, step_eq, p0, c0, q0]
      ring
    intro a b
    have he' : (fun e => F e j a b) = fun e => e*p0 0 a b + F 0 j a b := by
      funext e
      rw [he e, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [he']
    exact lead_linear _ _
  have h := lead_trace (F := F) hf q
  have hp : p0 0 * p0 0 = (p0 0).trace • p0 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [p0, Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two]
  rw [one_mul, power_trace hp hq, show (p0 0).trace = 1 by simp [p0, trace_fin_two],
    one_pow] at h
  obtain ⟨p, hd, hm, he⟩ := h.exact_degree one_ne_zero
  exact ⟨p, hd, hm, fun e => (he e).trans (anchor hq hη _ _ _)⟩

private def topMat (t : ℂ) : Mat := !![-1, t; -t, t^2]
private def midMat (t z : ℂ) : Mat := !![-t*(z+z⁻¹), t^2*z⁻¹; -t^2*z, 0]
private def botMat (t : ℂ) : Mat := !![1-t^2, 0; 0, 0]

private def pencil (η z t s : ℂ) (j : ℕ) : Mat :=
  s^2 • topMat t + (s • midMat t (η^j*z) + botMat t)

private theorem pencil_eq {e s t : ℂ} (h : e*s*t+(1-t^2)*(s^2-1) = 0) (η z : ℂ) :
    pencil η z t s = fun j => (s*t) • step (c0 e s t) (p0 t) (q0 t) η z j := by
  ext j i l
  fin_cases i <;> fin_cases l <;>
    simp [pencil, topMat, midMat, botMat, step_eq, c0, p0, q0]
  all_goals first | linear_combination -h | ring

private theorem leftProduct_smul (a : ℂ) (M : ℕ → Mat) (q : ℕ) :
    leftProduct (fun j => a • M j) q = a^q • leftProduct M q := by
  induction q with
  | zero => simp [leftProduct]
  | succ i ih =>
    rw [leftProduct, ih, leftProduct, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ']

private theorem top_trace (t : ℂ) (hq : 0 < q) : ((topMat t)^q).trace = (t^2-1)^q := by
  have h : topMat t * topMat t = (topMat t).trace • topMat t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [topMat, Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two] <;> ring
  rw [power_trace h hq]
  simp [topMat, trace_fin_two, sub_eq_neg_add]

private theorem bottom_trace (η z t : ℂ) (hq : 0 < q) :
    (leftProduct (pencil η z t 0) q).trace = (1-t^2)^q := by
  have h : botMat t * botMat t = (botMat t).trace • botMat t := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [botMat, Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two]
  have hpow (i : ℕ) : leftProduct (pencil η z t 0) i = (botMat t)^i := by
    induction i with
    | zero => simp [leftProduct]
    | succ i ih => rw [leftProduct, ih, pow_succ']; simp [pencil]
  rw [hpow, power_trace h hq]
  simp [botMat, trace_fin_two]

/-- The phase polynomial has degree 2q and a nonzero constant term.
The relation with the center trace holds on the complex surface. -/
theorem phase_polynomial (hq : 0 < q) (hη : IsPrimitiveRoot η q) {t : ℂ} (ht : t^2 ≠ 1) :
    ∃ p : ℂ[X], p.natDegree = 2*q ∧ p.leadingCoeff = (t^2-1)^q ∧
      p.eval 0 = (1-t^2)^q ∧
      ∀ e s, e*s*t+(1-t^2)*(s^2-1) = 0 → p.eval s = (s*t)^q * center η q e s t := by
  have hf (j : ℕ) : MatLead 2 (fun s => pencil η (centerPhase q) t s j) (topMat t) := by
    intro a b
    simp only [pencil, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact lead_quadratic _ _ _
  have h := lead_trace (F := pencil η (centerPhase q) t) hf q
  rw [top_trace t hq] at h
  obtain ⟨p, hd, hm, he⟩ := h.exact_degree (pow_ne_zero _ (sub_ne_zero.mpr ht))
  refine ⟨p, hd, hm, (he 0).trans (bottom_trace _ _ _ hq), fun e s hs => ?_⟩
  rw [he, pencil_eq hs, leftProduct_smul, trace_smul, smul_eq_mul, anchor hq hη]

end CriticalAMO.Chambers
