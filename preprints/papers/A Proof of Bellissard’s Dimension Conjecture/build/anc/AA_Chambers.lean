module

public import AA_TraceGraph
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-! # Chambers formula for the periodic Laurent transfer matrices

We use finite orbit sums, with the new transfer matrix always on the left.
The sign for the actual matrices F is minus for both extreme modes,
including in the case of even period.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Periodic Tangent Finset Matrix
open scoped Real

variable {A P Q : Mat} {η z : ℂ} {q n : ℕ} {k : ℤ}

def step (A P Q : Mat) (η z : ℂ) (i : ℕ) : Mat :=
  A + (-(η^i)) • z • P + (-(η⁻¹^i)) • z⁻¹ • Q

theorem step_eq (A P Q : Mat) (η z : ℂ) (i : ℕ) :
    step A P Q η z i = A - (η^i * z) • P - (η^i * z)⁻¹ • Q := by
  simp [step, neg_smul, smul_smul, sub_eq_add_neg, inv_pow, mul_comm z⁻¹]

private theorem leftProduct_shift (M : ℕ → Mat) (i : ℕ) :
    leftProduct M (i+1) = leftProduct (fun j => M (j+1)) i * M 0 := by
  induction i with
  | zero => simp [leftProduct]
  | succ i ih => rw [leftProduct, ih, leftProduct, mul_assoc]

theorem trace_shift (hq : 0 < q) (hη : η ^ q = 1) (A P Q : Mat) (z : ℂ) :
    (leftProduct (step A P Q η (η*z)) q).trace =
      (leftProduct (step A P Q η z) q).trace := by
  have heq : step A P Q η (η*z) = fun i => step A P Q η z (i+1) := by
    ext i : 1
    simp only [step_eq, pow_succ, mul_assoc]
  rw [heq]
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  have hlast : step A P Q η z (i+1) = step A P Q η z 0 := by
    simp [step_eq, hη]
  rw [leftProduct_shift (step A P Q η z), leftProduct, hlast, trace_mul_comm]

private def mode (A P Q : Mat) (η : ℂ) (q n : ℕ) (k : ℤ) (z : ℂ) : Mat :=
  ∑ j ∈ range q, (η^j * z)^k • leftProduct (step A P Q η (η^j * z)) n

private theorem mode_succ (hη : η ≠ 0) (hz : z ≠ 0) (A P Q : Mat)
    (q n : ℕ) (k : ℤ) :
    mode A P Q η q (n+1) k z = A * mode A P Q η q n k z +
      (-(η^n)) • (P * mode A P Q η q n (k+1) z) +
      (-(η⁻¹^n)) • (Q * mode A P Q η q n (k-1) z) := by
  simp only [mode, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have hw := mul_ne_zero (pow_ne_zero j hη) hz
  simp only [leftProduct, step, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    zpow_add₀ hw, zpow_one, zpow_sub₀ hw, div_eq_mul_inv]
  simp only [smul_smul, mul_left_comm (a := (η ^ j * z) ^ k)]

private def edgeCoeff (η : ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ range n, -(η^j)

private theorem edgeCoeff_eq (hq : 0 < q) (hη : IsPrimitiveRoot η q) :
    edgeCoeff η q = -1 := by
  have hh := hη.pow_sub_pow_eq_prod_sub_mul (0 : ℂ) 1 hq
  have hi : (range q).image (fun i => η^i) = Polynomial.nthRootsFinset q (1 : ℂ) := by
    classical
    ext x
    simp only [Polynomial.nthRootsFinset, hη.nthRoots_eq (one_pow q),
      Multiset.mem_toFinset, Multiset.mem_map, Multiset.mem_range, Finset.mem_image,
      Finset.mem_range, mul_one]
  rw [← hi, prod_image] at hh
  · simpa [zero_pow hq.ne', edgeCoeff] using hh.symm
  · simpa using hη.injOn_pow_mul (one_ne_zero : (1 : ℂ) ≠ 0)

private theorem pow_zpow_comm (η : ℂ) (i : ℕ) (k : ℤ) :
    (η ^ i) ^ k = (η ^ k) ^ i := by
  rw [← zpow_natCast η i, ← zpow_natCast (η ^ k) i,
    ← _root_.zpow_mul, ← _root_.zpow_mul, mul_comm]

private theorem mode_zero (A P Q : Mat) (η z : ℂ) (q : ℕ) (k : ℤ) :
    mode A P Q η q 0 k z = ((∑ j ∈ range q, (η^k)^j) * z^k) • (1 : Mat) := by
  simp only [mode, leftProduct, mul_zpow, pow_zpow_comm, Finset.sum_mul, Finset.sum_smul]

private theorem modes_cancel (hη : IsPrimitiveRoot η q)
    (hk : k ≠ 0) (h₁ : -(q : ℤ) < k) (h₂ : k < q) :
    ∑ j ∈ range q, (η^k)^j = 0 := by
  have hne : η^k ≠ 1 := by
    rw [Ne, hη.zpow_eq_one_iff_dvd]
    exact fun hd => hk (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega))
  have he : (η^k)^q = 1 := by rw [← pow_zpow_comm, hη.pow_eq_one, _root_.one_zpow]
  exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sub_ne_zero.mpr hne.symm)
    (by rw [mul_neg_geom_sum, he, sub_self])

/-- The positive extreme is isolated by the condition k+n=q. The
negative one is obtained by replacing (η,z,k,P) with (η⁻¹,z⁻¹,-k,Q). -/
private def edge (P : Mat) (η : ℂ) (q n : ℕ) (k : ℤ) (z : ℂ) : Mat :=
  if k + n = q then (edgeCoeff η n * (q * (z^q - 1))) • P^n else 0

private theorem edge_succ (P : Mat) (η : ℂ) (q n : ℕ) (k : ℤ) (z : ℂ) :
    edge P η q (n+1) k z = (-(η^n)) • (P * edge P η q n (k+1) z) := by
  have hk : k + ((n+1 : ℕ) : ℤ) = k + 1 + n := by omega
  simp only [edge, hk]
  split
  · rw [edgeCoeff, prod_range_succ, mul_comm _ (-(η^n)), mul_assoc, pow_succ',
      mul_smul_comm, smul_smul, edgeCoeff]
  · simp

private theorem mode_zero_sub (hq : 0 < q) (hη : IsPrimitiveRoot η q) (A P Q : Mat)
    (z : ℂ) (h₁ : -(q : ℤ) ≤ k) (h₂ : k ≤ q) :
    mode A P Q η q 0 k z - mode A P Q η q 0 k 1 =
      edge P η q 0 k z + edge Q η⁻¹ q 0 (-k) z⁻¹ := by
  rw [mode_zero, mode_zero, ← sub_smul, ← mul_sub]
  by_cases hp : k = q
  · subst k
    have hn : -(q : ℤ) ≠ q := by omega
    simp [edge, edgeCoeff, hη.zpow_eq_one, hn]
  by_cases hn : k = -(q : ℤ)
  · subst k
    simp [edge, edgeCoeff, hη.zpow_eq_one, hp]
  by_cases hk : k = 0
  · subst k
    simp [edge, hp]
  rw [modes_cancel hη hk (by omega) (by omega)]
  have hp' : -k ≠ (q : ℤ) := by omega
  simp [edge, hp, hp']

/-- The weighted finite orbit sum is independent of z when |k|+n<q.
On the boundary only the two pure products can survive. -/
private theorem mode_sub (hq : 0 < q) (hη : IsPrimitiveRoot η q) (hz : z ≠ 0)
    (A P Q : Mat) (h₁ : -(q : ℤ) + n ≤ k) (h₂ : k + n ≤ q) :
    mode A P Q η q n k z - mode A P Q η q n k 1 =
      edge P η q n k z + edge Q η⁻¹ q n (-k) z⁻¹ := by
  induction n generalizing k with
  | zero => exact mode_zero_sub hq hη A P Q z (by omega) (by omega)
  | succ n ih =>
    have hne := hη.ne_zero hq.ne'
    rw [mode_succ hne hz, mode_succ hne one_ne_zero,
      add_sub_add_comm, add_sub_add_comm, ← smul_sub, ← smul_sub, ← mul_sub,
      ← mul_sub, ← mul_sub, ih (k := k) (by omega) (by omega),
      ih (k := k+1) (by omega) (by omega), ih (k := k-1) (by omega) (by omega),
      edge_succ, edge_succ, show -(k-1) = -k + 1 by omega]
    have e₁ : k + n ≠ (q : ℤ) := by omega
    have e₂ : -k + n ≠ (q : ℤ) := by omega
    have e₃ : -(k+1) + n ≠ (q : ℤ) := by omega
    have e₄ : k - 1 + n ≠ (q : ℤ) := by omega
    simp only [edge, ite_eq_right e₁, ite_eq_right e₂, ite_eq_right e₃, ite_eq_right e₄, add_zero,
      mul_zero, zero_add]

private theorem trace_mode (hq : 0 < q) (hη : IsPrimitiveRoot η q) (A P Q : Mat)
    (z : ℂ) : (mode A P Q η q q 0 z).trace =
      (q : ℂ) * (leftProduct (step A P Q η z) q).trace := by
  have hi (j : ℕ) : (leftProduct (step A P Q η (η^j * z)) q).trace =
      (leftProduct (step A P Q η z) q).trace := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, trace_shift hq hη.pow_eq_one, ih]
  simp [mode, Matrix.trace_sum, hi]

theorem trace_sub (hq : 0 < q) (hη : IsPrimitiveRoot η q) (hz : z ≠ 0)
    (A P Q : Mat) :
    (leftProduct (step A P Q η z) q).trace - (leftProduct (step A P Q η 1) q).trace =
      -(z^q - 1) * (P^q).trace - ((z^q)⁻¹ - 1) * (Q^q).trace := by
  have hs := congrArg Matrix.trace (mode_sub (k := 0) (n := q) hq hη hz A P Q
    (by omega) (by omega))
  rw [Matrix.trace_sub, trace_mode hq hη, trace_mode hq hη, Matrix.trace_add] at hs
  simp only [edge, zero_add, neg_zero, ite_true, edgeCoeff_eq hq hη,
    edgeCoeff_eq hq hη.inv, Matrix.trace_smul, smul_eq_mul, inv_pow] at hs
  apply mul_left_cancel₀ (show (q : ℂ) ≠ 0 by exact_mod_cast hq.ne')
  linear_combination hs

/-- The constant Fourier coefficient for the original, unsigned F. -/
def center (η : ℂ) (q : ℕ) (e s t : ℂ) : ℂ :=
  (leftProduct (step (c0 e s t) (p0 t) (q0 t) η 1) q).trace + 2

theorem trace_laurent (hq : 0 < q) (hη : IsPrimitiveRoot η q) (hz : z ≠ 0)
    (e s t : ℂ) :
    (leftProduct (step (c0 e s t) (p0 t) (q0 t) η z) q).trace =
      center η q e s t - (z^q + (z^q)⁻¹) := by
  have hp : IsIdempotentElem (p0 t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [p0, Matrix.mul_apply, Fin.sum_univ_two]
  have hm : IsIdempotentElem (q0 t) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q0, Matrix.mul_apply, Fin.sum_univ_two]
  have hs := trace_sub hq hη hz (c0 e s t) (p0 t) (q0 t)
  rw [hp.pow_eq hq.ne', hm.pow_eq hq.ne',
    show (p0 t).trace = 1 by simp [p0, trace_fin_two],
    show (q0 t).trace = 1 by simp [q0, trace_fin_two]] at hs
  unfold center
  linear_combination hs

def phases (r : ℝ) (x : Circle) (j : ℕ) : Circle :=
  (Circle.exp (2 * π * r))^j * x

def root (r : ℝ) : ℂ := Circle.exp (2 * π * r)

theorem root_primitive {p : ℕ} (hq : 0 < q) (hp : p.Coprime q) :
    IsPrimitiveRoot (root (p / (q : ℝ))) q := by
  unfold root
  rw [Circle.coe_exp]
  push_cast
  rw [mul_right_comm _ _ Complex.I]
  exact Complex.isPrimitiveRoot_exp_of_coprime p q hq.ne' hp

variable {r : ℝ}

theorem trace_F (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (e : ℝ) (s : ℂ) (k : ℝ) (x : Circle) :
    (leftProduct (RotationJet.F e s k ∘ phases r x) q).trace =
      center (root r) q e s (Complex.I*k) - ((x : ℂ)^q + ((x : ℂ)^q)⁻¹) := by
  have hf : RotationJet.F e s k ∘ phases r x =
      step (c0 e s (Complex.I*k)) (p0 (Complex.I*k)) (q0 (Complex.I*k)) (root r) x := by
    ext j : 1
    simp [step_eq, RotationJet.F, ConePairing.laurent, RotationJet.z, phases, root]
  rw [hf]
  exact trace_laurent hq hη (Circle.coe_ne_zero x) _ _ _

theorem leftProduct_neg (M : ℕ → Mat) (q : ℕ) :
    leftProduct (fun i => -M i) q = ((-1 : ℂ)^q) • leftProduct M q := by
  induction q with
  | zero => simp [leftProduct]
  | succ i ih =>
    rw [leftProduct, ih, leftProduct, mul_smul_comm, neg_mul, pow_succ, mul_neg_one,
      neg_smul, smul_neg]

private theorem sign {p : ℕ} (hq : 0 < q) (hp : p.Coprime q) :
    -((-1 : ℂ)^q) = (-1)^(p*(q-1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  rw [Nat.succ_sub_one, pow_succ, mul_neg_one, neg_neg]
  rcases Nat.even_or_odd n with hn | hn
  · rw [Nat.mul_comm, pow_mul, hn.neg_one_pow, one_pow]
  · have he : Even (n+1) := hn.add_one
    have hodd : Odd p := (hp.of_dvd_right (even_iff_two_dvd.mp he)).odd_of_right
    rw [pow_mul, hodd.neg_one_pow]

/-- Exactly the sign of (U2) in Unitary §1, where T is the negative
of the actual matrix. No determinant or surface assumption is required. -/
theorem trace_T {p : ℕ} (hq : 0 < q) (hp : p.Coprime q)
    (e : ℝ) (s : ℂ) (k : ℝ) (x : Circle) :
    let r : ℝ := p / (q : ℝ)
    (leftProduct (fun j => -(RotationJet.F e s k ∘ phases r x) j) q).trace =
      (-1)^q * center (root r) q e s (Complex.I*k) +
        (-1)^(p*(q-1)) * ((x : ℂ)^q + ((x : ℂ)^q)⁻¹) := by
  dsimp only
  rw [leftProduct_neg (RotationJet.F e s k ∘ phases (p / (q : ℝ)) x), Matrix.trace_smul,
    smul_eq_mul, trace_F hq (root_primitive hq hp), ← sign hq hp]
  ring

theorem phases_cycle (hη : IsPrimitiveRoot (root r) q) (x : Circle) :
    Set.InjOn (phases r x) {i | i < q} ∧
      (∀ i < q, RotationJet.rot r (phases r x i) = phases r x (i+1)) ∧
      phases r x q = phases r x 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj he
    apply hη.injOn_pow_mul (Circle.coe_ne_zero x) (mem_range.mpr hi) (mem_range.mpr hj)
    simpa [phases, root] using congrArg (fun y : Circle => (y : ℂ)) he
  · intro i _
    simp [phases, RotationJet.rot, pow_succ', mul_assoc]
  · apply Circle.ext
    simpa [phases, root] using congrArg (fun y : ℂ => y * (x : ℂ)) hη.pow_eq_one

theorem trace_cos (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (e : ℝ) (s : ℂ) (k θ : ℝ) :
    (leftProduct (RotationJet.F e s k ∘ phases r (Circle.exp θ)) q).trace =
      center (root r) q e s (Complex.I*k) - 2 * (Real.cos (q*θ) : ℂ) := by
  rw [trace_F hq hη, ← Circle.coe_pow, ← Circle.exp_natCast_mul,
    Circle.coe_exp, Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  ring

/-- A single phase works simultaneously for all parameters of a curve. -/
def centerPhase (q : ℕ) : Circle := Circle.exp ((π/2) / q)

theorem centerPhase_pow (hq : 0 < q) :
    (centerPhase q : ℂ)^q = Complex.I := by
  rw [centerPhase, ← Circle.coe_pow, ← Circle.exp_natCast_mul, mul_div_cancel₀ _ (by
    exact_mod_cast hq.ne'), Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem trace_center (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (e : ℝ) (s : ℂ) (k : ℝ) :
    (leftProduct (RotationJet.F e s k ∘ phases r (centerPhase q)) q).trace =
      center (root r) q e s (Complex.I*k) := by
  rw [trace_F hq hη, centerPhase_pow hq, Complex.inv_I, add_neg_cancel, sub_zero]

end CriticalAMO.Chambers

namespace CriticalAMO.RotationJet.Chart
open Chambers Set
open scoped NNReal

/-- The only spectral equation required for a periodic trace graph is
vanishing of the constant Fourier coefficient along the given curve.
In particular the orbit does not depend on the height parameter. -/
theorem traceGraph_of_center {C : Chart} {L : ℝ≥0} {r a b : ℝ} {q : ℕ} {w : ℝ → ℝ}
    (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hl : LipschitzOnWith L w (uIcc a b)) (hd : DifferentiableOn ℝ w (uIoo a b))
    (hr : ∀ y ∈ uIoo a b, C.Regular (w y) y)
    (hz : ∀ y ∈ uIoo a b, center (root r) q (C.energy (w y) y)
        (C.phase (w y) y) (Complex.I*y) = 0) : C.TraceGraph L r w a b := by
  obtain ⟨hi, hs, hp⟩ := phases_cycle hη (centerPhase q)
  refine ⟨hl, hd, hr, q, phases r (centerPhase q), hq, hi, hs, hp, fun y hy => ?_⟩
  rw [trace_center hq hη, hz y hy]

end CriticalAMO.RotationJet.Chart
