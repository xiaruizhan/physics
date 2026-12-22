module

public import AA_Deformation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! # From weak covariance to the finite-dimensional Laurent pairing

All matrix integrals are componentwise. Only the constant, ±1 and +2
moments are used. No Fourier expansion of a measure has to converge.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConeBridge

open Matrix MeasureTheory ConePairing
open Tangent (Jet)

variable {α : Type*} [MeasurableSpace α] {T : α → α} {z : α → ℂ}
    {η : ℂ} {C P Q : Mat} {A B N : α → Mat}

structure Base (z : α → ℂ) (T : α → α) (η : ℂ) (C P Q : Mat) (N : α → Mat) : Prop where
  hz : Measurable z
  hi : Function.Injective z
  hu : ∀ x, ‖z x‖ = 1
  hne : η ≠ 0
  hpow : Function.Injective (fun n : ℕ => η^n)
  hT : Measurable T
  hrot : ∀ x, z (T x) = η * z x
  hNM : ∀ x, N x * laurent z C P Q x = 1
  hN : Density N

theorem Base.test (b : Base z T η C P Q N) : Test z :=
  ⟨b.hz, 1, fun x => (b.hu x).le⟩

theorem Base.inv (b : Base z T η C P Q N) : Test (fun x => (z x)⁻¹) :=
  ⟨b.hz.inv, 1, fun x => by simp [b.hu]⟩

theorem Base.ne (b : Base z T η C P Q N) (x : α) : z x ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [b.hu]; exact one_ne_zero)

private theorem dc (D : Mat) : Density (fun _ : α => D) := fun i j => Test.const (D i j)

private theorem da (hA : Density A) (hB : Density B) : Density (fun x => A x + B x) :=
  fun i j => (hA i j).add (hB i j)

private theorem ds {f : α → ℂ} (hf : Test f) (hA : Density A) :
    Density (fun x => f x • A x) := fun i j => hf.mul (hA i j)

theorem Base.dense (b : Base z T η C P Q N) (D R S : Mat) :
    Density (laurent z D R S) :=
  ((dc D).sub (Density.smul_const b.test R)).sub (Density.smul_const b.inv S)

def mi (μ : Measure α) (A : α → Mat) : Mat := Matrix.of (fun i j => ∫ x, A x i j ∂μ)

def half (μ : Measure α) (A : α → Mat) := (2 : ℂ)⁻¹ • mi μ A

def pos (μ : Measure α) (z : α → ℂ) (A : α → Mat) :=
  mi μ (fun x => (z x)⁻¹ • A x)

def neg (μ : Measure α) (z : α → ℂ) (A : α → Mat) :=
  mi μ (fun x => z x • A x)

def second (μ : Measure α) (z : α → ℂ) (A : α → Mat) :=
  mi μ (fun x => (z x)⁻¹ • ((z x)⁻¹ • A x))

variable {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

omit [IsFiniteMeasure μ] in
theorem half_add : half μ A + half μ A = mi μ A := by
  rw [half, ← add_smul, show (2 : ℂ)⁻¹ + 2⁻¹ = 1 by ring, one_smul]

private theorem mi_add (hA : Density A) (hB : Density B) :
    mi μ (fun x => A x + B x) = mi μ A + mi μ B := by
  ext i j
  exact integral_add ((hA i j).integrable μ) ((hB i j).integrable μ)

private theorem mi_sub (hA : Density A) (hB : Density B) :
    mi μ (fun x => A x - B x) = mi μ A - mi μ B := by
  ext i j
  exact integral_sub ((hA i j).integrable μ) ((hB i j).integrable μ)

omit [IsFiniteMeasure μ] in
private theorem mi_smul (c : ℂ) (A : α → Mat) :
    mi μ (fun x => c • A x) = c • mi μ A := by
  ext i j
  exact integral_const_mul c (fun x => A x i j)

private theorem mi_left (D : Mat) (hA : Density A) :
    mi μ (fun x => D * A x) = D * mi μ A := by
  ext i j
  simp only [mi, of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [integral_add (((Test.const (D i 0)).mul (hA 0 j)).integrable μ)
    (((Test.const (D i 1)).mul (hA 1 j)).integrable μ), integral_const_mul, integral_const_mul]

private theorem mi_right (D : Mat) (hA : Density A) :
    mi μ (fun x => A x * D) = mi μ A * D := by
  ext i j
  simp only [mi, of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [integral_add (((hA i 0).mul (Test.const (D 0 j))).integrable μ)
    (((hA i 1).mul (Test.const (D 1 j))).integrable μ), integral_mul_const, integral_mul_const]

private theorem mi_trace (hA : Density A) :
    (mi μ A).trace = ∫ x, (A x).trace ∂μ := by
  simp only [trace_fin_two, mi, of_apply]
  exact (integral_add ((hA 0 0).integrable μ) ((hA 1 1).integrable μ)).symm

omit [IsFiniteMeasure μ] in
private theorem transported (ca : Covariant T (laurent z C P Q) N μ A)
    {f : α → ℂ} (hf : Test f) :
    mi μ (fun x => f (T x) • conj (laurent z C P Q) N A x) =
      mi μ (fun x => f x • A x) := by
  ext i j
  simpa [mi, trace_mul_single] using ca f hf (single j i 1)

omit [IsFiniteMeasure μ] in
theorem mi_conj (ca : Covariant T (laurent z C P Q) N μ A) :
    mi μ (conj (laurent z C P Q) N A) = mi μ A := by
  simpa only [one_smul] using transported ca (Test.const 1)

omit [IsFiniteMeasure μ] in
theorem pos_conj (b : Base z T η C P Q N) (ca : Covariant T (laurent z C P Q) N μ A) :
    pos μ z (conj (laurent z C P Q) N A) = η • pos μ z A := by
  have h := transported ca b.inv
  simp only [b.hrot, mul_inv, mul_smul, mi_smul] at h
  unfold pos
  rw [← h, smul_inv_smul₀ b.hne]

omit [IsFiniteMeasure μ] in
theorem neg_conj (b : Base z T η C P Q N) (ca : Covariant T (laurent z C P Q) N μ A) :
    neg μ z (conj (laurent z C P Q) N A) = η⁻¹ • neg μ z A := by
  have h := transported ca b.test
  simp only [b.hrot, mul_smul, mi_smul] at h
  unfold neg
  rw [← h, inv_smul_smul₀ b.hne]

omit [IsFiniteMeasure μ] in
theorem second_conj (b : Base z T η C P Q N) (ca : Covariant T (laurent z C P Q) N μ A) :
    second μ z (conj (laurent z C P Q) N A) = η^2 • second μ z A := by
  have h := transported ca (b.inv.mul b.inv)
  have he (x : α) : (z (T x))⁻¹ * (z (T x))⁻¹ = (η^2)⁻¹ * ((z x)⁻¹ * (z x)⁻¹) := by
    rw [b.hrot, mul_inv, ← inv_pow]
    ring
  simp only [he, mul_smul, mi_smul] at h
  unfold second
  rw [← h, smul_inv_smul₀ (pow_ne_zero _ b.hne)]

private theorem laurent_right (b : Base z T η C P Q N) (hA : Density A) (D R S : Mat) :
    mi μ (fun x => A x * laurent z D R S x) =
      mi μ A * D - neg μ z A * R - pos μ z A * S := by
  have d := hA.mul (dc D)
  have r := (ds b.test hA).mul (dc R)
  have s := (ds b.inv hA).mul (dc S)
  simp only [laurent, mul_sub, Matrix.mul_smul, ← Matrix.smul_mul]
  rw [mi_sub (d.sub r) s, mi_sub d r, mi_right D hA, mi_right R (ds b.test hA),
    mi_right S (ds b.inv hA)]
  rfl

private theorem laurent_left (b : Base z T η C P Q N) (hA : Density A) (D R S : Mat) :
    mi μ (fun x => laurent z D R S x * A x) =
      D * mi μ A - R * neg μ z A - S * pos μ z A := by
  have d := (dc D).mul hA
  have r := (dc R).mul (ds b.test hA)
  have s := (dc S).mul (ds b.inv hA)
  simp only [laurent, sub_mul, Matrix.smul_mul, ← Matrix.mul_smul]
  rw [mi_sub (d.sub r) s, mi_sub d r, mi_left D hA, mi_left R (ds b.test hA),
    mi_left S (ds b.inv hA)]
  rfl

private theorem equality (b : Base z T η C P Q N) (hA : Density A) :
    let B := conj (laurent z C P Q) N A
    mi μ B * C - neg μ z B * P - pos μ z B * Q =
      C * mi μ A - P * neg μ z A - Q * pos μ z A := by
  dsimp only
  rw [← laurent_left b hA, ← laurent_right b (hA.conj (b.dense C P Q) b.hN)]
  simp only [conj, mul_assoc, b.hNM, mul_one]

theorem balanced (b : Base z T η C P Q N) (hA : Density A)
    (ca : Covariant T (laurent z C P Q) N μ A) :
    Deformation.Balanced C P Q (half μ A) (pos μ z A) (neg μ z A) η := by
  have h := equality (μ := μ) b hA
  simp only [mi_conj ca, pos_conj b ca, neg_conj b ca, Matrix.smul_mul,
    ← half_add (μ := μ) (A := A), add_mul, mul_add] at h
  unfold Deformation.Balanced Deformation.middle Tangent.comm
  rw [← sub_eq_zero] at h ⊢
  rw [← h]
  abel

theorem second_relation (b : Base z T η C P Q N) (hA : Density A)
    (ca : Covariant T (laurent z C P Q) N μ A) :
    η • (pos μ z A * C) - C * pos μ z A - (half μ A + half μ A) * P +
      P * (half μ A + half μ A) + Q * second μ z A - η^2 • (second μ z A * Q) = 0 := by
  have h := equality (μ := μ) b (ds b.inv hA)
  dsimp only at h
  have hc : conj (laurent z C P Q) N (fun x => (z x)⁻¹ • A x) =
      fun x => (z x)⁻¹ • conj (laurent z C P Q) N A x := by
    funext x
    simp only [conj, Matrix.mul_smul, Matrix.smul_mul]
  rw [hc] at h
  have he (D : α → Mat) : neg μ z (fun x => (z x)⁻¹ • D x) = mi μ D := by
    simp only [neg, smul_inv_smul₀ (b.ne _)]
  rw [he, he, mi_conj ca] at h
  change pos μ z (conj (laurent z C P Q) N A) * C - mi μ A * P -
    second μ z (conj (laurent z C P Q) N A) * Q =
      C * pos μ z A - P * mi μ A - Q * second μ z A at h
  rw [pos_conj b ca, second_conj b ca, Matrix.smul_mul, Matrix.smul_mul,
    ← sub_eq_zero] at h
  rw [half_add, ← h]
  abel

def eval (z : α → ℂ) (D : Jet) := laurent z D.1 D.2.1 D.2.2

omit [MeasurableSpace α] in
private theorem eval_add (z : α → ℂ) (D E : Jet) (x : α) :
    eval z (D + E) x = eval z D x + eval z E x := by
  simp only [eval, laurent, Prod.fst_add, Prod.snd_add, smul_add]
  abel

omit [MeasurableSpace α] in
private theorem eval_smul (z : α → ℂ) (D : Jet) (k : ℂ) (x : α) :
    eval z (k • D) x = k • eval z D x := by
  simp only [eval, laurent, Prod.smul_fst, Prod.smul_snd, smul_sub]
  rw [smul_comm k (z x), smul_comm k (z x)⁻¹]

omit [MeasurableSpace α] in
private theorem eval_gauge (z : α → ℂ) (C P Q H : Mat) (x : α) :
    eval z (Tangent.gauge C P Q H) x = Tangent.comm H (laurent z C P Q x) := by
  simp only [eval, laurent, Tangent.gauge_apply, Tangent.comm, mul_sub, sub_mul, smul_sub,
    Matrix.smul_mul, Matrix.mul_smul]
  abel

theorem Base.eval (b : Base z T η C P Q N) (D : Jet) : Density (eval z D) :=
  b.dense _ _ _

/-- The weak pairing as a linear functional on arbitrary Laurent jets. -/
def L (μ : Measure α) [IsFiniteMeasure μ] (b : Base z T η C P Q N) (hA : Density A) :
    Jet →ₗ[ℂ] ℂ where
  toFun D := ∫ x, (A x * (N x * eval z D x)).trace ∂μ
  map_add' := by
    intro D E
    simp only [eval_add, mul_add, trace_add]
    exact integral_add ((hA.mul (b.hN.mul (b.eval D))).trace.integrable μ)
      ((hA.mul (b.hN.mul (b.eval E))).trace.integrable μ)
  map_smul' := by
    intro k D
    simp only [eval_smul, Matrix.mul_smul, trace_smul, smul_eq_mul, integral_const_mul]
    rfl

theorem L_apply (b : Base z T η C P Q N) (hA : Density A) (D : Jet) :
    L μ b hA D = ∫ x, (A x * (N x * eval z D x)).trace ∂μ := rfl

theorem gauge_zero (b : Base z T η C P Q N) (hA : Density A)
    (ca : Covariant T (laurent z C P Q) N μ A) : Tangent.G C P Q ≤ (L μ b hA).ker := by
  rintro _ ⟨H, rfl⟩
  rw [LinearMap.mem_ker, L_apply]
  have hconj := hA.conj (b.dense C P Q) b.hN
  have he (x) : (A x * (N x * eval z (Tangent.gauge C P Q H) x)).trace =
      (conj (laurent z C P Q) N A x * H).trace - (A x * H).trace := by
    rw [eval_gauge, Tangent.comm, mul_sub, ← mul_assoc (N x) (laurent z C P Q x),
      b.hNM, one_mul, mul_sub, trace_sub, ← mul_assoc (N x), ← mul_assoc (A x),
      trace_mul_cycle, conj]
    simp only [mul_assoc]
  simp only [he]
  rw [integral_sub ((hconj.mul (dc H)).trace.integrable μ)
    ((hA.mul (dc H)).trace.integrable μ), sub_eq_zero]
  simpa only [one_mul] using ca _ (Test.const 1) H

/-- Horizontal pairing in terms of the three moments in the end-jet obstruction.
The inverse expansion is the usual two-by-two adjugate formula. -/
theorem horizontal_eq (b : Base z T η C P Q N) (hA : Density A)
    (hNform : ∀ x, N x = C.trace • (1 : Mat) - C -
      z x • (1 - P) - (z x)⁻¹ • (1 - Q)) (D : Mat) :
    L μ b hA (D, 0, 0) =
      Deformation.horizontal (half μ A) (pos μ z A) (neg μ z A)
        ((C.trace • (1 : Mat) - C) * D) (-(1 - Q) * D) (-(1 - P) * D) := by
  let V := (C.trace • (1 : Mat) - C) * D
  let R := (1 - P) * D
  let W := (1 - Q) * D
  have he (x) : N x * eval z (D, 0, 0) x = laurent z V R W x := by
    simp [eval, laurent, hNform, V, R, W, sub_mul]
  rw [L_apply]
  simp only [he]
  rw [← mi_trace (hA.mul (b.dense V R W)), laurent_right b hA]
  simp only [V, R, W, Deformation.horizontal, ← half_add (μ := μ) (A := A),
    add_mul, trace_sub, trace_add, neg_mul, mul_neg, trace_neg]
  ring

omit [MeasurableSpace α] in
private theorem quotient_expansion (z : α → ℂ) (P Q : Mat) (t x : α) :
    quotient z P Q (t, x) = laurent z
      ((2 : ℂ)⁻¹ • (z t • P - (z t)⁻¹ • Q)) (-((2 : ℂ)⁻¹ • P)) ((2 : ℂ)⁻¹ • Q) x := by
  simp only [quotient, laurent]
  module

private theorem middle_eq {U X Y : Mat} (hb : Deformation.Balanced C P Q U X Y η) :
    Deformation.middle C Q U X η = (2 : ℂ)⁻¹ •
      (Deformation.middle C Q U X η - Deformation.middle C P U Y η⁻¹) := by
  unfold Deformation.Balanced at hb
  rw [hb]
  module

/-- (C3) as an equality of the integrated quotient and the concrete Laurent jet. -/
theorem deformation_eq (b : Base z T η C P Q N) (hA : Density A)
    (ca : Covariant T (laurent z C P Q) N μ A) (t : α) :
    mi μ (fun x => conj (laurent z C P Q) N A x * quotient z P Q (t, x) -
      quotient z P Q (t, x) * A x) =
      eval z (Deformation.jet C P Q (half μ A) (pos μ z A) η) t := by
  let D := (2 : ℂ)⁻¹ • (z t • P - (z t)⁻¹ • Q)
  let R := -((2 : ℂ)⁻¹ • P)
  let S := (2 : ℂ)⁻¹ • Q
  have hconj := hA.conj (b.dense C P Q) b.hN
  have hq := b.dense D R S
  simp only [quotient_expansion]
  rw [mi_sub (hconj.mul hq) (hq.mul hA), laurent_right b hconj, laurent_left b hA,
    mi_conj ca, neg_conj b ca, pos_conj b ca]
  simp only [eval, Deformation.jet, laurent]
  rw [middle_eq (balanced b hA ca)]
  simp only [Deformation.middle, Tangent.comm, half, D, R, S, mul_sub, sub_mul, mul_neg,
    neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  module

/-- (C2) for the actual weak functional and the jet used by (K6). -/
theorem pairing_zero [MeasurableEq α] (b : Base z T η C P Q N) (hA : Density A)
    (hB : Density B) (ca : Covariant T (laurent z C P Q) N μ A)
    (cb : Covariant T (laurent z C P Q) N ν B) :
    L ν b hB (Deformation.jet C P Q (half μ A) (pos μ z A) η) = 0 := by
  rw [L_apply]
  refine Eq.trans (integral_congr_ae ?_)
    (ConePairing.laurent_pairing_zero b.hz b.hi b.hu b.hne b.hpow b.hT b.hrot
      C P Q b.hNM b.hN hA hB ca cb)
  refine .of_forall fun t => ?_
  have hconj := hA.conj (b.dense C P Q) b.hN
  have hq : Density (fun x => quotient z P Q (t, x)) :=
    (quotient_bounded b.test b.inv P Q).comp (measurable_const.prodMk measurable_id)
  have hD := (hconj.mul hq).sub (hq.mul hA)
  dsimp only
  rw [← deformation_eq b hA ca, ← mi_left (N t) hD,
    ← mi_left (B t) ((dc (N t)).mul hD), mi_trace ((dc (B t)).mul ((dc (N t)).mul hD))]
  rfl

/-! ## Explicit inverse on the standard parameter surface -/

open Tangent (c0 p0 q0)

def inverse (z : α → ℂ) (C P Q : Mat) :=
  laurent z (C.trace • (1 : Mat) - C) (1 - P) (1 - Q)

variable {e s t : ℂ}

omit [MeasurableSpace α] in
private theorem inverse_eq_adj (z : α → ℂ) (e s t : ℂ) (x : α) :
    let M := laurent z (c0 e s t) (p0 t) (q0 t) x
    inverse z (c0 e s t) (p0 t) (q0 t) x = M.trace • (1 : Mat) - M := by
  have hp : (p0 t).trace = 1 := by simp [p0, trace_fin_two]
  have hq : (q0 t).trace = 1 := by simp [q0, trace_fin_two]
  simp only [inverse, laurent, trace_sub, trace_smul, hp, hq, smul_eq_mul, mul_one]
  module

private theorem adj_products (D : Mat) (h : D 0 0 * D 1 1 - D 0 1 * D 1 0 = 1) :
    (D.trace • (1 : Mat) - D) * D = 1 ∧ D * (D.trace • (1 : Mat) - D) = 1 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | linear_combination h | ring

omit [MeasurableSpace α] in
theorem inverse_products (h : e*s*t + (1-t^2)*(s^2-1) = 0) {x : α} (hn : z x ≠ 0) :
    let M := laurent z (c0 e s t) (p0 t) (q0 t) x
    let F := inverse z (c0 e s t) (p0 t) (q0 t) x
    F * M = 1 ∧ M * F = 1 := by
  dsimp only
  rw [inverse_eq_adj]
  apply adj_products
  simp [laurent, c0, p0, q0]
  linear_combination h + t^2 * mul_inv_cancel₀ hn

/-- The inverse expansion required by `horizontal_eq` is automatic. -/
theorem Base.inverse_form (b : Base z T η (c0 e s t) (p0 t) (q0 t) N)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) (x : α) :
    N x = (c0 e s t).trace • (1 : Mat) - c0 e s t -
      z x • (1 - p0 t) - (z x)⁻¹ • (1 - q0 t) := by
  change N x = inverse z (c0 e s t) (p0 t) (q0 t) x
  have hr := (inverse_products h (b.ne x)).2
  exact (mul_one (N x)).symm.trans (by rw [← hr, ← mul_assoc, b.hNM, one_mul])

/-- Construct the weak-pairing setup directly from the phase and surface equation. -/
theorem Base.ofSurface (hz : Measurable z) (hi : Function.Injective z)
    (hu : ∀ x, ‖z x‖ = 1) (hne : η ≠ 0)
    (hpow : Function.Injective (fun n : ℕ => η^n)) (hT : Measurable T)
    (hrot : ∀ x, z (T x) = η * z x) (h : e*s*t + (1-t^2)*(s^2-1) = 0) :
    Base z T η (c0 e s t) (p0 t) (q0 t) (inverse z (c0 e s t) (p0 t) (q0 t)) := by
  refine ⟨hz, hi, hu, hne, hpow, hT, hrot, ?_, ?_⟩
  · intro x
    have hn : z x ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    exact (inverse_products h hn).1
  · have h₁ : Test z := ⟨hz, 1, fun x => (hu x).le⟩
    have h₂ : Test (fun x => (z x)⁻¹) := ⟨hz.inv, 1, fun x => by simp [hu]⟩
    exact ((dc _).sub (Density.smul_const h₁ _)).sub (Density.smul_const h₂ _)

end CriticalAMO.ConeBridge
