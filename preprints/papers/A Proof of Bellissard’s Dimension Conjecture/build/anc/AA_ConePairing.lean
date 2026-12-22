module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # Covariant matrix measures: diagonal and off-diagonal cancellation

The matrix-valued measures are represented by bounded matrix densities against
finite positive scalar measures. No decay of Fourier coefficients is assumed.
-/

@[expose] public section
noncomputable section

namespace CriticalAMO.ConePairing
open Matrix MeasureTheory Filter Set
open scoped Topology

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Bounded measurable complex test functions. -/
def Test (f : X → ℂ) : Prop := Measurable f ∧ ∃ c : ℝ, ∀ x, ‖f x‖ ≤ c

namespace Test

variable {f g : X → ℂ}

theorem const (c : ℂ) : Test (fun _ : X => c) := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

theorem add (hf : Test f) (hg : Test g) : Test (fun x => f x + g x) := by
  obtain ⟨a, ha⟩ := hf.2
  obtain ⟨b, hb⟩ := hg.2
  exact ⟨hf.1.add hg.1, a + b, fun x =>
    (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem sub (hf : Test f) (hg : Test g) : Test (fun x => f x - g x) := by
  obtain ⟨a, ha⟩ := hf.2
  obtain ⟨b, hb⟩ := hg.2
  exact ⟨hf.1.sub hg.1, a + b, fun x =>
    (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))⟩

theorem mul (hf : Test f) (hg : Test g) : Test (fun x => f x * g x) := by
  obtain ⟨a, ha⟩ := hf.2
  obtain ⟨b, hb⟩ := hg.2
  exact ⟨hf.1.mul hg.1, a * b, fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (ha x) (hb x)
      (norm_nonneg _) ((norm_nonneg _).trans (ha x)))⟩

theorem comp (hf : Test f) {r : Y → X} (hr : Measurable r) : Test (fun y => f (r y)) := by
  obtain ⟨a, ha⟩ := hf.2
  exact ⟨hf.1.comp hr, a, fun y => ha (r y)⟩

theorem integrable (hf : Test f) (μ : Measure X) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨a, ha⟩ := hf.2
  exact Integrable.of_bound hf.1.aestronglyMeasurable a (.of_forall ha)

end Test

def Density (A : X → Mat) : Prop := ∀ i j, Test (fun x => A x i j)

def conj (M N A : X → Mat) (x : X) : Mat := M x * A x * N x

variable {T : X → X} {A B M N : X → Mat} {μ ν : Measure X}

theorem Density.mul (hA : Density A) (hB : Density B) : Density (fun x => A x * B x) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

theorem Density.sub (hA : Density A) (hB : Density B) : Density (fun x => A x - B x) :=
  fun i j => (hA i j).sub (hB i j)

theorem Density.smul_const {f : X → ℂ} (hf : Test f) (C : Mat) :
    Density (fun x => f x • C) := fun i j => hf.mul (Test.const (C i j))

theorem Density.conj (hA : Density A) (hM : Density M) (hN : Density N) :
    Density (conj M N A) := (hM.mul hA).mul hN

theorem Density.comp (hA : Density A) {r : Y → X} (hr : Measurable r) :
    Density (fun y => A (r y)) := fun i j => (hA i j).comp hr

theorem Density.trace (hA : Density A) : Test (fun x => (A x).trace) := by
  simp only [trace_fin_two]
  exact (hA 0 0).add (hA 1 1)

/-- (C1), tested against constant matrices and bounded scalar functions. -/
def Covariant (T : X → X) (M N : X → Mat) (μ : Measure X) (A : X → Mat) : Prop :=
  ∀ f : X → ℂ, Test f → ∀ C : Mat,
    (∫ x, f (T x) * (conj M N A x * C).trace ∂μ) = ∫ x, f x * (A x * C).trace ∂μ

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Fubini and the two weak transport identities, before passing to a singular kernel. -/
theorem bounded_cancellation (hT : Measurable T) (hM : Density M) (hN : Density N)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {K : X × X → ℂ} (hk : Test K) (hinv : ∀ t x, K (T t, T x) = K (t, x)) :
    (∫ p, K p * ((conj M N B p.1 * conj M N A p.2).trace -
      (B p.1 * A p.2).trace) ∂ν.prod μ) = 0 := by
  have da := (hA.conj hM hN).comp (measurable_snd (α := X))
  have db := (hB.conj hM hN).comp (measurable_fst (β := X))
  have a := hA.comp (measurable_snd (α := X))
  have b := hB.comp (measurable_fst (β := X))
  have hl := (hk.mul (db.mul da).trace).integrable (ν.prod μ)
  have hr := (hk.mul (b.mul a).trace).integrable (ν.prod μ)
  have hm := ((hk.comp ((hT.comp measurable_fst).prodMk measurable_snd)).mul
    (db.mul a).trace).integrable (ν.prod μ)
  simp only [mul_sub]
  rw [integral_sub hl hr, sub_eq_zero, integral_prod _ hl, integral_prod_symm _ hr]
  calc
    _ = ∫ t, ∫ x, K (T t, x) * (conj M N B t * A x).trace ∂μ ∂ν := by
      refine integral_congr_ae (.of_forall fun t => ?_)
      have hc := ca (fun x => K (T t, x))
        (hk.comp (measurable_const.prodMk measurable_id)) (conj M N B t)
      simp only [hinv] at hc
      simpa only [trace_mul_comm (conj M N B t)] using hc
    _ = ∫ x, ∫ t, K (T t, x) * (conj M N B t * A x).trace ∂ν ∂μ :=
      (integral_prod _ hm).symm.trans (integral_prod_symm _ hm)
    _ = _ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      exact cb (fun t => K (t, x)) (hk.comp (measurable_id.prodMk measurable_const)) (A x)

/-- The *combined* kernel need only be integrable. No integrability requirement
is placed on either of the two singular terms separately. -/
theorem combined_cancellation (hT : Measurable T) (hM : Density M) (hN : Density N)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {K : X × X → ℂ} (hk : Measurable K) (hinv : ∀ t x, K (T t, T x) = K (t, x))
    {F : X × X → ℂ} (hf : Integrable F (ν.prod μ))
    (he : ∀ᵐ p ∂ν.prod μ, F p = K p * ((conj M N B p.1 * conj M N A p.2).trace -
      (B p.1 * A p.2).trace)) : (∫ p, F p ∂ν.prod μ) = 0 := by
  let S (n : ℕ) := {p | ‖K p‖ ≤ (n : ℝ)}
  let G (n : ℕ) := (S n).indicator F
  have hs (n) : MeasurableSet (S n) := measurableSet_le hk.norm measurable_const
  have hz (n) : (∫ p, G n p ∂ν.prod μ) = 0 := by
    have hb : Test ((S n).indicator K) := by
      refine ⟨hk.indicator (hs n), n, fun p => ?_⟩
      by_cases h : p ∈ S n
      · rw [indicator_of_mem h]; exact h
      · rw [indicator_of_notMem h, norm_zero]; exact Nat.cast_nonneg _
    have hi (t x) : (S n).indicator K (T t, T x) = (S n).indicator K (t, x) := by
      simp only [S, indicator, mem_ofPred_eq, hinv]
    refine Eq.trans (integral_congr_ae ?_) (bounded_cancellation hT hM hN hA hB ca cb hb hi)
    filter_upwards [he] with p hp
    by_cases h : p ∈ S n <;> simp [G, h, hp]
  have hlim : Tendsto (fun n => ∫ p, G n p ∂ν.prod μ) atTop (𝓝 (∫ p, F p ∂ν.prod μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
      (fun n => (hf.indicator (hs n)).aestronglyMeasurable) hf.norm ?_ ?_
    · intro n
      exact .of_forall fun p => norm_indicator_le_norm_self _ _
    · refine .of_forall fun p => ?_
      obtain ⟨m, hm⟩ := exists_nat_ge ‖K p‖
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      exact (indicator_of_mem (show p ∈ S n from hm.trans (Nat.cast_le.mpr hn)) F).symm
  simp only [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

section Atoms
variable [MeasurableSingletonClass X]

/-- The atom of the matrix measure, not its density. -/
def atom (μ : Measure X) (A : X → Mat) (x : X) : Mat := μ.real {x} • A x

omit [IsFiniteMeasure μ] in
theorem atom_covariant (hi : Function.Injective T) (ca : Covariant T M N μ A) (x : X) :
    atom μ A (T x) = M x * atom μ A x * N x := by
  let f : X → ℂ := ({T x} : Set X).indicator (fun _ => 1)
  have hf : Test f := by
    refine ⟨measurable_const.indicator (measurableSet_singleton _), 1, fun y => ?_⟩
    simpa using norm_indicator_le_norm_self (s := {T x}) (fun _ => (1 : ℂ)) y
  apply ext_iff_trace_mul_right.mpr
  intro C
  have hc := ca f hf C
  have l : (fun y => f (T y) * (conj M N A y * C).trace) =
      ({x} : Set X).indicator (fun y => (conj M N A y * C).trace) := by
    funext y
    by_cases e : y = x <;> simp [f, hi.eq_iff, e]
  have r : (fun y => f y * (A y * C).trace) =
      ({T x} : Set X).indicator (fun y => (A y * C).trace) := by
    funext y
    by_cases e : y = T x <;> simp [f, e]
  rw [l, r, integral_indicator (measurableSet_singleton _),
    integral_indicator (measurableSet_singleton _), integral_singleton, integral_singleton] at hc
  simpa only [atom, conj, Matrix.mul_smul, Matrix.smul_mul, trace_smul] using hc.symm

theorem atom_tends_zero (hA : Density A) {r : ℕ → X} (hr : Function.Injective r)
    (μ : Measure X) [IsFiniteMeasure μ] (i j : Fin 2) :
    Tendsto (fun n => atom μ A (r n) i j) atTop (𝓝 0) := by
  have hs := summable_measure_toReal (μ := μ) (f := fun n => {r n})
    (fun n => measurableSet_singleton _) (fun _ _ h => disjoint_singleton.mpr (hr.ne h))
  obtain ⟨c, hc⟩ := (hA i j).2
  refine squeeze_zero_norm (a := fun n => μ.real {r n} * c) (fun n => ?_) ?_
  · simp only [atom, Matrix.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (hc _) measureReal_nonneg
  · simpa using hs.tendsto_atTop_zero.mul_const c

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem invariant_zero {x : X} {f : X → ℂ}
    (he : ∀ y, f (T y) = f y) (hl : Tendsto (fun n => f (T^[n] x)) atTop (𝓝 0)) :
    f x = 0 := by
  have h (n : ℕ) : f (T^[n] x) = f x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', he, ih]
  simp only [h] at hl
  exact tendsto_nhds_unique tendsto_const_nhds hl

private theorem trace_conj (m n a : Mat) (h : n * m = 1) :
    (m * a * n).trace = a.trace := by
  rw [trace_mul_cycle, h, one_mul]

/-- A free orbit rules out every nonzero constant trace on that orbit. -/
theorem atom_trace_zero (hi : Function.Injective T) (hNM : ∀ x, N x * M x = 1)
    (hA : Density A) (ca : Covariant T M N μ A)
    {x : X} (hx : Function.Injective (fun n : ℕ => T^[n] x)) : (atom μ A x).trace = 0 := by
  refine invariant_zero (T := T) (f := fun y => (atom μ A y).trace) (x := x) ?_ ?_
  · intro y
    rw [atom_covariant hi ca, trace_conj _ _ _ (hNM y)]
  · simpa only [trace_fin_two, add_zero] using
      (atom_tends_zero hA hx μ 0 0).add (atom_tends_zero hA hx μ 1 1)

theorem atom_trace_mul_zero (hi : Function.Injective T) (hNM : ∀ x, N x * M x = 1)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {x : X} (hx : Function.Injective (fun n : ℕ => T^[n] x)) :
    (atom μ A x * atom ν B x).trace = 0 := by
  refine invariant_zero (T := T) (f := fun y => (atom μ A y * atom ν B y).trace) (x := x) ?_ ?_
  · intro y
    rw [atom_covariant hi ca, atom_covariant hi cb, ← mul_assoc, ← mul_assoc,
      mul_assoc (M y * atom μ A y) (N y), hNM, mul_one, mul_assoc (M y),
      trace_conj _ _ _ (hNM y)]
  · have ha := atom_tends_zero hA hx μ
    have hb := atom_tends_zero hB hx ν
    simpa only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, add_zero] using
      (((ha 0 0).mul (hb 0 0)).add ((ha 0 1).mul (hb 1 0))).add
        (((ha 1 0).mul (hb 0 1)).add ((ha 1 1).mul (hb 1 1)))

private theorem minors_zero (x y z u v w : ℂ) (ha : x^2 + y*z = 0)
    (hb : u^2 + v*w = 0) (hab : 2*x*u + y*w + z*v = 0) :
    x*v = y*u ∧ x*w = z*u ∧ y*w = z*v := by
  refine ⟨?_, ?_, ?_⟩ <;> apply sub_eq_zero.mp <;> apply sq_eq_zero_iff.mp
  · linear_combination v^2 * ha + y^2 * hb - y*v * hab
  · linear_combination w^2 * ha + z^2 * hb - z*w * hab
  · linear_combination (y*w + z*v - 2*x*u) * hab + 4*u^2 * ha - 4*y*z * hb

/-- A totally isotropic subspace of the trace form on complex traceless
two-by-two matrices has dimension at most one. -/
theorem collinear_of_traces {a b : Mat} (ha : a.trace = 0) (hb : b.trace = 0)
    (haa : (a * a).trace = 0) (hbb : (b * b).trace = 0) (hab : (a * b).trace = 0) :
    a = 0 ∨ ∃ c : ℂ, b = c • a := by
  rw [trace_fin_two] at ha hb
  have ea : a 1 1 = -a 0 0 := eq_neg_of_add_eq_zero_right ha
  have eb : b 1 1 = -b 0 0 := eq_neg_of_add_eq_zero_right hb
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ea, eb] at haa hbb hab
  have qa : (a 0 0)^2 + a 0 1 * a 1 0 = 0 := by linear_combination haa / 2
  have qb : (b 0 0)^2 + b 0 1 * b 1 0 = 0 := by linear_combination hbb / 2
  obtain ⟨h₁, h₂, h₃⟩ := minors_zero _ _ _ _ _ _ qa qb (by linear_combination hab)
  have minors (i j k l : Fin 2) : a i j * b k l = a k l * b i j := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [ea, eb, h₁, h₂, h₃]
  by_cases h : ∀ i j, a i j = 0
  · exact .inl (Matrix.ext h)
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  refine .inr ⟨b i j / a i j, ?_⟩
  ext k l
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hij,
    mul_comm, minors, mul_comm]

/-- Common atoms are collinear even without the positivity assumption of (C4). -/
theorem atoms_collinear (hi : Function.Injective T) (hNM : ∀ x, N x * M x = 1)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {x : X} (hx : Function.Injective (fun n : ℕ => T^[n] x)) :
    atom μ A x = 0 ∨ ∃ c : ℂ, atom ν B x = c • atom μ A x :=
  collinear_of_traces (atom_trace_zero hi hNM hA ca hx) (atom_trace_zero hi hNM hB cb hx)
    (atom_trace_mul_zero hi hNM hA hA ca ca hx) (atom_trace_mul_zero hi hNM hB hB cb cb hx)
    (atom_trace_mul_zero hi hNM hA hB ca cb hx)

theorem trace_commutator (a b Z : Mat) :
    (b * (a * Z - Z * a)).trace = ((b * a - a * b) * Z).trace := by
  rw [mul_sub, sub_mul, trace_sub, trace_sub, ← mul_assoc, ← mul_assoc,
    trace_mul_cycle b Z a]

/-- (C4) evaluated on the actual matrix atoms. -/
theorem diagonal_zero (hi : Function.Injective T) (hNM : ∀ x, N x * M x = 1)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {x : X} (hx : Function.Injective (fun n : ℕ => T^[n] x)) (Z : Mat) :
    (atom ν B x * (atom μ A x * Z - Z * atom μ A x)).trace = 0 := by
  rw [trace_commutator]
  rcases atoms_collinear hi hNM hA hB ca cb hx with h | ⟨c, h⟩
  · simp [h]
  · simp [h]

end Atoms

variable [MeasurableEq X]

private theorem measurable_atoms (μ : Measure X) [IsFiniteMeasure μ] :
    MeasurableSet {x | 0 < μ {x}} :=
  (Measure.countable_meas_level_set_pos (μ := μ) (measurable_id (α := X))).measurableSet

omit [MeasurableEq X] in
private theorem ae_atoms (μ : Measure X) [IsFiniteMeasure μ] (x : X) :
    ∀ᵐ y ∂μ, x ≠ y ∨ 0 < μ {y} := by
  by_cases h : μ {x} = 0
  · rw [ae_iff]
    exact measure_mono_null (fun y hy => (not_not.mp (not_or.mp hy).1).symm) h
  · refine .of_forall fun y => ?_
    by_cases e : x = y
    · exact .inr (e ▸ pos_iff_ne_zero.mpr h)
    · exact .inl e

/-- No nonatomic part of either scalar measure can charge the diagonal. -/
theorem ae_common_atoms (ν μ : Measure X) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    ∀ᵐ p ∂ν.prod μ, p.1 = p.2 → 0 < ν {p.1} ∧ 0 < μ {p.2} := by
  have he : MeasurableSet {p : X × X | p.1 ≠ p.2} := measurableSet_diagonal.compl
  have hl : ∀ᵐ p ∂ν.prod μ, p.1 ≠ p.2 ∨ 0 < ν {p.1} := by
    have hm : MeasurableSet {p : X × X | p.1 ≠ p.2 ∨ 0 < ν {p.1}} :=
      he.union ((measurable_atoms ν).preimage (measurable_fst (β := X)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    apply (Measure.ae_ae_comm (p := fun t x => t ≠ x ∨ 0 < ν {t}) hm).mpr
    exact .of_forall fun x => (ae_atoms ν x).mono fun t h => h.imp Ne.symm id
  have hr : ∀ᵐ p ∂ν.prod μ, p.1 ≠ p.2 ∨ 0 < μ {p.2} := by
    have hm : MeasurableSet {p : X × X | p.1 ≠ p.2 ∨ 0 < μ {p.2}} :=
      he.union ((measurable_atoms μ).preimage (measurable_snd (α := X)))
    rw [Measure.ae_prod_iff_ae_ae hm]
    exact .of_forall (ae_atoms μ)
  filter_upwards [hl, hr] with p l r e
  exact ⟨l.resolve_left (not_not.mpr e), r.resolve_left (not_not.mpr e)⟩

private theorem offdiag_algebra (a b m n u v : Mat) (k : ℂ) (hn : n * m = 1)
    (hv : v * u = 1) :
    (b * (n * (u * a * v * (k • (m - u)) - (k • (m - u)) * a))).trace =
      k * ((m * b * n * (u * a * v)).trace - (b * a).trace) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, Matrix.mul_smul,
    trace_smul, smul_eq_mul, mul_sub (u * a * v), sub_mul, mul_assoc (u * a) v u,
    hv, mul_one, sub_sub_sub_cancel_right, mul_sub n, ← mul_assoc n m, hn, one_mul,
    mul_sub b, trace_sub, ← mul_assoc n, ← mul_assoc b, trace_mul_cycle b (n * (u * a * v)) m]
  simp only [mul_assoc]

private theorem diag_algebra (a b m n q : Mat) (hn : n * m = 1) :
    (b * (n * (m * a * n * q - q * a))).trace =
      (b * (a * (n * q) - (n * q) * a)).trace := by
  rw [mul_sub n, ← mul_assoc n, ← mul_assoc n, ← mul_assoc n, hn, one_mul,
    mul_assoc, ← mul_assoc n q]

private theorem common_density_zero (hi : Function.Injective T) (hNM : ∀ x, N x * M x = 1)
    (hA : Density A) (hB : Density B) (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {x : X} (hx : Function.Injective (fun n : ℕ => T^[n] x)) (Z : Mat)
    (hm : 0 < μ {x}) (hn : 0 < ν {x}) :
    (B x * (A x * Z - Z * A x)).trace = 0 := by
  have h := diagonal_zero hi hNM hA hB ca cb hx Z
  rw [atom, atom, Matrix.smul_mul (μ.real {x}), Matrix.mul_smul, ← smul_sub,
    Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul] at h
  have ha : μ.real {x} ≠ 0 := mt (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hm.ne'
  have hb : ν.real {x} ≠ 0 := mt (measureReal_eq_zero_iff (measure_ne_top ν _)).mp hn.ne'
  exact (smul_eq_zero.mp ((smul_eq_zero.mp h).resolve_left hb)).resolve_left ha

/-- The integrand of (C2) after substituting the difference quotient from (C3).
Here `Q(t,x)` is the bounded extension of `K(t,x) • (M t - M x)`.
On the diagonal its value may be arbitrary. -/
def pairingKernel (M N A B : X → Mat) (Q : X × X → Mat) (p : X × X) : ℂ :=
  (B p.1 * (N p.1 * (conj M N A p.2 * Q p - Q p * A p.2))).trace

/-- (C2) in difference-quotient form. It suffices to know the bounded measurable
extension of the quotient; in particular no diagonal derivative is required. -/
theorem pairing_zero (hT : Measurable T) (hi : Function.Injective T)
    (free : ∀ x, Function.Injective (fun n : ℕ => T^[n] x)) (hNM : ∀ x, N x * M x = 1)
    (hM : Density M) (hN : Density N) (hA : Density A) (hB : Density B)
    (ca : Covariant T M N μ A) (cb : Covariant T M N ν B)
    {K : X × X → ℂ} (hk : Measurable K) (hinv : ∀ t x, K (T t, T x) = K (t, x))
    {Q : X × X → Mat} (hq : Density Q) (hd : ∀ t x, t ≠ x → Q (t, x) = K (t, x) • (M t - M x)) :
    (∫ t, ∫ x, pairingKernel M N A B Q (t, x) ∂μ ∂ν) = 0 := by
  have hf : Integrable (pairingKernel M N A B Q) (ν.prod μ) := by
    have d := (((hA.conj hM hN).comp measurable_snd).mul hq).sub
      (hq.mul (hA.comp measurable_snd))
    exact ((hB.comp measurable_fst).mul ((hN.comp measurable_fst).mul d)).trace.integrable _
  rw [← integral_prod _ hf]
  refine combined_cancellation hT hM hN hA hB ca cb hk hinv hf ?_
  filter_upwards [ae_common_atoms ν μ] with p hp
  rcases p with ⟨t, x⟩
  simp only [pairingKernel, conj]
  rw [← offdiag_algebra _ _ _ _ _ _ _ (hNM t) (hNM x)]
  by_cases h : t = x
  · subst t
    obtain ⟨hn, hm⟩ := hp rfl
    rw [diag_algebra _ _ _ _ _ (hNM x),
      common_density_zero hi hNM hA hB ca cb (free x) _ hm hn]
    simp
  · rw [hd t x h]

/-! ## Explicit quotient for the degree-one Laurent family in (K1) -/

def laurent (z : X → ℂ) (C P Q : Mat) (x : X) : Mat := C - z x • P - (z x)⁻¹ • Q

def cauchy (z : X → ℂ) (p : X × X) : ℂ :=
  (z p.2 + z p.1) / (2 * (z p.2 - z p.1))

def quotient (z : X → ℂ) (P Q : Mat) (p : X × X) : Mat :=
  ((2 : ℂ)⁻¹ * (z p.1 + z p.2)) • P - ((2 : ℂ)⁻¹ * ((z p.1)⁻¹ + (z p.2)⁻¹)) • Q

omit [MeasurableSpace X] [MeasurableEq X] in
theorem quotient_eq {z : X → ℂ} (hi : Function.Injective z) (hn : ∀ x, z x ≠ 0)
    (C P Q : Mat) {t x : X} (h : t ≠ x) :
    quotient z P Q (t, x) = cauchy z (t, x) • (laurent z C P Q t - laurent z C P Q x) := by
  have he := sub_ne_zero.mpr (hi.ne h.symm)
  have hx := hn x
  have ht := hn t
  ext i j
  simp only [quotient, cauchy, laurent, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

omit [MeasurableEq X] in
theorem quotient_bounded {z : X → ℂ} (hz : Test z) (hz' : Test (fun x => (z x)⁻¹))
    (P Q : Mat) : Density (quotient z P Q) := by
  have half := Test.const (X := X × X) (2 : ℂ)⁻¹
  have h (f : X → ℂ) (hf : Test f) :=
    half.mul ((hf.comp measurable_fst).add (hf.comp measurable_snd))
  exact (Density.smul_const (h _ hz) P).sub (Density.smul_const (h _ hz') Q)

omit [MeasurableSpace X] [MeasurableEq X] in
theorem cauchy_invariant {z : X → ℂ} {η : ℂ} (hne : η ≠ 0)
    (hrot : ∀ x, z (T x) = η * z x) (t x : X) :
    cauchy z (T t, T x) = cauchy z (t, x) := by
  simp only [cauchy, hrot, ← mul_add, ← mul_sub]
  rw [mul_left_comm (2 : ℂ) η, mul_div_mul_left _ _ hne]

/-- (C2) for the family of (K1). The phase is an injective measurable
parametrization of a subset of the unit circle, with nonrepeating powers of η. -/
theorem laurent_pairing_zero {z : X → ℂ} (hz : Measurable z) (hi : Function.Injective z)
    (hu : ∀ x, ‖z x‖ = 1) {η : ℂ} (hne : η ≠ 0)
    (hpow : Function.Injective (fun n : ℕ => η^n)) (hT : Measurable T)
    (hrot : ∀ x, z (T x) = η * z x)
    (C P Q : Mat) (hNM : ∀ x, N x * laurent z C P Q x = 1)
    (hN : Density N) (hA : Density A) (hB : Density B)
    (ca : Covariant T (laurent z C P Q) N μ A) (cb : Covariant T (laurent z C P Q) N ν B) :
    (∫ t, ∫ x, pairingKernel (laurent z C P Q) N A B (quotient z P Q) (t, x) ∂μ ∂ν) = 0 := by
  have hn (x) : z x ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hti : Function.Injective T := by
    intro x y e
    exact hi (mul_left_cancel₀ hne (by rw [← hrot, ← hrot, e]))
  have free (x) : Function.Injective (fun n : ℕ => T^[n] x) := by
    have it (n : ℕ) : z (T^[n] x) = η^n * z x := by
      induction n with
      | zero => simp
      | succ n ih => rw [Function.iterate_succ_apply', hrot, ih, pow_succ', mul_assoc]
    intro m n e
    exact hpow (mul_right_cancel₀ (hn x) (by rw [← it, ← it]; exact congrArg z e))
  have h₁ : Test z := ⟨hz, 1, fun x => (hu x).le⟩
  have h₂ : Test (fun x => (z x)⁻¹) := ⟨hz.inv, 1, fun x => by simp [hu]⟩
  have hc : Density (fun _ : X => C) := fun i j => Test.const _
  have hm : Density (laurent z C P Q) :=
    (hc.sub (Density.smul_const h₁ P)).sub (Density.smul_const h₂ Q)
  have hk : Measurable (cauchy z) := by
    unfold cauchy
    exact ((hz.comp measurable_snd).add (hz.comp measurable_fst)).div
      (measurable_const.mul ((hz.comp measurable_snd).sub (hz.comp measurable_fst)))
  exact pairing_zero hT hti free hNM hm hN hA hB ca cb hk (cauchy_invariant hne hrot)
    (quotient_bounded h₁ h₂ P Q) (fun _ _ h => quotient_eq hi hn C P Q h)

end CriticalAMO.ConePairing
