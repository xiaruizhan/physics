module

public import AA_ConePositive
public import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Joint probability laws give nonzero positive matrix densities

The second variable parametrizes the real unit circle. A conditional law
over the phase gives a real two-by-two Gram matrix. Its elementary rank
decomposition and the explicit real frame give positivity on every fiber.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConeLimit

open Matrix MeasureTheory ConePositive
open ConeBridge (mi)
open ConePairing (Density Test)
open Tangent (Mat)

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {u v : β → ℝ}

def atom (k : ℝ) (u v : β → ℝ) (y : β) : Mat :=
  rankJ (fx k (u y) (v y)) (fx k (v y) (u y))

private theorem abs_bound {x y : ℝ} (h : x^2 + y^2 = 1) : |x| ≤ 1 := by
  nlinarith [sq_nonneg y, sq_abs x]

private theorem test_real (hu : Measurable u) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1) :
    Test (fun y => (u y : ℂ)) :=
  ⟨Complex.continuous_ofReal.measurable.comp hu, 1, fun y => by
    simpa using abs_bound (hn y)⟩

private theorem test_frame (k : ℝ) (hu : Test (fun y => (u y : ℂ)))
    (hv : Test (fun y => (v y : ℂ))) :
    Test (fun y => fx k (u y) (v y)) :=
  ((Test.const (r k + 1 : ℂ)).mul hu).add ((Test.const (Complex.I * k)).mul hv)

theorem atom_bounded (k : ℝ) (hu : Measurable u) (hv : Measurable v)
    (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1) : Density (atom k u v) := by
  have U := test_real hu hn
  have V := test_real hv (fun y => (add_comm _ _).trans (hn y))
  have X := test_frame k U V
  have Y := test_frame k V U
  intro i j
  fin_cases i <;> fin_cases j <;> simp [atom, rankJ, sq]
  · exact X.mul Y
  · simpa using (Test.const (-1)).mul (X.mul X)
  · exact Y.mul Y
  · simpa using (Test.const (-1)).mul (X.mul Y)

private theorem int_moments (μ : Measure β) [IsProbabilityMeasure μ]
    (hu : Measurable u) (hv : Measurable v) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1) :
    Integrable (fun y => u y ^ 2) μ ∧ Integrable (fun y => u y * v y) μ ∧
      Integrable (fun y => v y ^ 2) μ := by
  refine ⟨Integrable.of_bound ((hu.pow_const 2).aestronglyMeasurable) 1 ?_,
    Integrable.of_bound (hu.mul hv).aestronglyMeasurable 1 ?_,
    Integrable.of_bound ((hv.pow_const 2).aestronglyMeasurable) 1 ?_⟩
  · exact .of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [hn y, sq_nonneg (v y)]
  · exact .of_forall fun y => by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [hn y, sq_nonneg (u y - v y), sq_nonneg (u y + v y)]
  · exact .of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      linarith [hn y, sq_nonneg (u y)]

private theorem gram (μ : Measure β) [IsProbabilityMeasure μ]
    (hu : Measurable u) (hv : Measurable v) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1) :
    let a := ∫ y, u y ^ 2 ∂μ
    let b := ∫ y, u y * v y ∂μ
    let c := ∫ y, v y ^ 2 ∂μ
    0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c ∧ a+c = 1 := by
  obtain ⟨h₁, h₂, h₃⟩ := int_moments μ hu hv hn
  have htr : (∫ y, u y ^ 2 ∂μ) + (∫ y, v y ^ 2 ∂μ) = 1 := by
    rw [← integral_add h₁ h₃]
    simp [hn]
  have hq (p q : ℝ) : 0 ≤ p^2 * (∫ y, u y ^ 2 ∂μ) +
      2*p*q * (∫ y, u y * v y ∂μ) + q^2 * (∫ y, v y ^ 2 ∂μ) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (h₁.const_mul _) (h₂.const_mul _),
      ← integral_add (f := fun y => p^2 * u y ^ 2 + 2*p*q * (u y * v y))
        ((h₁.const_mul (p^2)).add (h₂.const_mul (2*p*q))) (h₃.const_mul _)]
    refine integral_nonneg fun y => ?_
    change 0 ≤ p^2 * u y^2 + 2*p*q * (u y * v y) + q^2 * v y^2
    convert sq_nonneg (p * u y + q * v y) using 1
    ring
  intro a b c
  refine ⟨integral_nonneg (fun _ => sq_nonneg _), integral_nonneg (fun _ => sq_nonneg _), ?_, htr⟩
  change a + c = 1 at htr
  change ∀ p q, 0 ≤ p^2*a + 2*p*q*b + q^2*c at hq
  have hprod : (a*c-b^2)*(a+c) ≥ 0 := by
    linarith only [hq b (-a), hq c (-b)]
  rw [htr, mul_one] at hprod
  exact sub_nonneg.mp hprod

private theorem cholesky {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b^2 ≤ a*c) :
    ∃ p q w : ℝ, a = p^2 ∧ b = p*q ∧ c = q^2 + w^2 := by
  by_cases h : a = 0
  · have h' : b = 0 := sq_eq_zero_iff.mp (le_antisymm (by simpa [h] using hb) (sq_nonneg _))
    exact ⟨0, 0, Real.sqrt c, by simp [h], by simp [h'], by simp [Real.sq_sqrt hc]⟩
  have hp := ha.lt_of_ne (Ne.symm h)
  have hv : (b / Real.sqrt a)^2 ≤ c := by
    rw [div_pow, Real.sq_sqrt ha, div_le_iff₀ hp, mul_comm c]
    exact hb
  refine ⟨Real.sqrt a, b / Real.sqrt a, Real.sqrt (c - (b / Real.sqrt a)^2),
    (Real.sq_sqrt ha).symm, ?_, ?_⟩
  · rw [mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']
  · rw [Real.sq_sqrt (sub_nonneg.mpr hv), add_sub_cancel]

def r₁ (k : ℝ) := rankJ (fx k 1 0) (fx k 0 1)
def r₃ (k : ℝ) := rankJ (fx k 0 1) (fx k 1 0)
def r₂ (k : ℝ) := rankJ (fx k 1 1) (fx k 1 1) - r₁ k - r₃ k

/-- The real symmetric matrix (a,b;b,c), carried by Fₖ and multiplied by J. -/
def framed (k a b c : ℝ) : Mat := (a : ℂ) • r₁ k + (b : ℂ) • r₂ k + (c : ℂ) • r₃ k

private theorem framed_pair (k p q w : ℝ) :
    framed k (p^2) (p*q) (q^2 + w^2) =
      rankJ (fx k p q) (fx k q p) + rankJ (fx k 0 w) (fx k w 0) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [framed, r₁, r₂, r₃, rankJ, fx] <;> ring

theorem positive_of_psd (k : ℝ) {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b^2 ≤ a*c) :
    Positive k (framed k a b c) := by
  obtain ⟨p, q, w, rfl, rfl, rfl⟩ := cholesky ha hc hb
  rw [framed_pair]
  exact positive_frame _ _ _ _ _

omit [MeasurableSpace β] in
private theorem atom_eq (k : ℝ) (u v : β → ℝ) (y : β) :
    atom k u v y = framed k (u y ^ 2) (u y * v y) (v y ^ 2) := by
  have hz : rankJ (fx k 0 0) (fx k 0 0) = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rankJ, fx]
  simpa [atom, hz] using (framed_pair k (u y) (v y) 0).symm

private theorem integral_three {μ : Measure β} {f g h : β → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) (a b c : ℂ) :
    (∫ y, (f y : ℂ)*a + (g y : ℂ)*b + (h y : ℂ)*c ∂μ) =
      ↑(∫ y, f y ∂μ) * a + ↑(∫ y, g y ∂μ) * b + ↑(∫ y, h y ∂μ) * c := by
  have A : Integrable (fun y => (f y : ℂ)*a) μ := hf.ofReal.mul_const a
  have B : Integrable (fun y => (g y : ℂ)*b) μ := hg.ofReal.mul_const b
  have C : Integrable (fun y => (h y : ℂ)*c) μ := hh.ofReal.mul_const c
  rw [integral_add (f := fun y => (f y : ℂ)*a + (g y : ℂ)*b) (A.add B) C, integral_add A B]
  simp only [integral_mul_const, integral_complex_ofReal]

theorem mi_atom (μ : Measure β) [IsProbabilityMeasure μ] (k : ℝ) (hu : Measurable u)
    (hv : Measurable v) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1) :
    mi μ (atom k u v) = framed k (∫ y, u y ^ 2 ∂μ)
      (∫ y, u y * v y ∂μ) (∫ y, v y ^ 2 ∂μ) := by
  obtain ⟨h₁, h₂, h₃⟩ := int_moments μ hu hv hn
  ext i j
  simp only [mi, of_apply, atom_eq, framed, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact integral_three h₁ h₂ h₃ _ _ _

theorem framed_nonzero (k b : ℝ) {a c : ℝ} (h : a + c = 1) : framed k a b c ≠ 0 := by
  have he : framed k a b c 1 0 - framed k a b c 0 1 =
      (((r k : ℂ) + 1)^2 + (Complex.I * k)^2) * (↑(a+c) : ℂ) +
        4 * (r k + 1 : ℂ) * Complex.I * k * b := by
    simp [framed, r₁, r₂, r₃, rankJ, fx]
    ring
  intro hz
  rw [hz, h] at he
  have hreal : 0 = 2 * (r k + 1) := by
    have hm : (r k)^2 = 1 + k^2 := Real.sq_sqrt (by positivity)
    have hr := congrArg Complex.re he
    simp [sq] at hr
    nlinarith
  linarith [r_pos k]

private theorem mi_trace_mul (μ : Measure β) [IsFiniteMeasure μ]
    {A : β → Mat} (hA : Density A) (D : Mat) :
    (mi μ A * D).trace = ∫ y, (A y * D).trace ∂μ := by
  have hD : Density (fun _ : β => D) := fun i j => Test.const (D i j)
  have hmi : mi μ (fun y => A y * D) = mi μ A * D := by
    ext i j
    simp only [mi, of_apply, Matrix.mul_apply, Fin.sum_univ_two]
    rw [integral_add (((hA i 0).mul (hD 0 j)).integrable μ)
      (((hA i 1).mul (hD 1 j)).integrable μ), integral_mul_const, integral_mul_const]
  rw [← hmi]
  simp only [mi, trace_fin_two, of_apply]
  exact (integral_add (((hA.mul hD) 0 0).integrable μ)
    (((hA.mul hD) 1 1).integrable μ)).symm

variable [StandardBorelSpace β] [Nonempty β]

def density (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (k : ℝ) (u v : β → ℝ) (x : α) :=
  mi (ρ.condKernel x) (atom k u v)

variable (ρ : Measure (α × β)) [IsProbabilityMeasure ρ] (k : ℝ)
    (hu : Measurable u) (hv : Measurable v) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1)

include hu hv hn

theorem density_bounded : Density (density ρ k u v) := by
  intro i j
  obtain ⟨hm, c, hc⟩ := atom_bounded k hu hv hn i j
  refine ⟨(hm.stronglyMeasurable.integral_kernel (κ := ρ.condKernel)).measurable, c, ?_⟩
  intro x
  simpa [density, mi] using norm_integral_le_of_norm_le_const
    (μ := ρ.condKernel x) (.of_forall hc)

theorem density_positive (x : α) : Positive k (density ρ k u v x) := by
  obtain ⟨ha, hc, hb, _⟩ := gram (ρ.condKernel x) hu hv hn
  rw [density, mi_atom _ _ hu hv hn]
  exact positive_of_psd k ha hc hb

theorem density_nonzero : ¬ density ρ k u v =ᵐ[ρ.fst] 0 := by
  intro he
  obtain ⟨x, hx⟩ := he.exists
  obtain ⟨_, _, _, h⟩ := gram (ρ.condKernel x) hu hv hn
  rw [density, mi_atom _ _ hu hv hn] at hx
  exact framed_nonzero k _ h hx

/-- All bounded measurable matrix tests are preserved by disintegration. -/
theorem integral_pair {B : α → Mat} (hB : Density B) :
    (∫ x, (density ρ k u v x * B x).trace ∂ρ.fst) =
      ∫ p, (atom k u v p.2 * B p.1).trace ∂ρ := by
  have ha := atom_bounded k hu hv hn
  have hi := ((ha.comp measurable_snd).mul (hB.comp measurable_fst)).trace.integrable ρ
  rw [← Measure.integral_condKernel hi]
  exact integral_congr_ae (.of_forall fun x => mi_trace_mul _ ha (B x))

theorem integral_entry {f : α → ℂ} (hf : Test f) (i j : Fin 2) :
    (∫ x, f x * density ρ k u v x i j ∂ρ.fst) =
      ∫ p, f p.1 * atom k u v p.2 i j ∂ρ := by
  have ha := atom_bounded k hu hv hn i j
  have hi := ((hf.comp measurable_fst).mul (ha.comp measurable_snd)).integrable ρ
  rw [← Measure.integral_condKernel hi]
  exact integral_congr_ae (.of_forall fun x =>
    (integral_const_mul (μ := ρ.condKernel x) (f x) (fun y => atom k u v y i j)).symm)

/-- A weak covariance test against a fixed matrix is a special case. -/
theorem integral_weighted {f : α → ℂ} (hf : Test f) {B : α → Mat} (hB : Density B) :
    (∫ x, f x * (density ρ k u v x * B x).trace ∂ρ.fst) =
      ∫ p, f p.1 * (atom k u v p.2 * B p.1).trace ∂ρ := by
  have hd : Density (fun x => f x • B x) := fun i j => hf.mul (hB i j)
  simpa only [Matrix.mul_smul, trace_smul, smul_eq_mul] using integral_pair ρ k hu hv hn hd

end CriticalAMO.ConeLimit
