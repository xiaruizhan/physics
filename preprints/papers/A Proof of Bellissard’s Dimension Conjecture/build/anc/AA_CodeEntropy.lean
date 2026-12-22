module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entropy of finite codes and empirical mixtures

All logarithms are natural. Conditional entropy is expressed in terms of
an array of joint probabilities, including rows of mass zero.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Finset Real

variable {I U V : Type*} [Fintype U] [Fintype V]

/-- Entropy of a finite probability vector. -/
def codeEntropy (p : V → ℝ) : ℝ := ∑ v, negMulLog (p v)

/-- Contribution of a row to the conditional entropy. A row of zero
mass contributes zero, without a positivity hypothesis on its atoms. -/
def codeRowEntropy (p : V → ℝ) : ℝ :=
  (∑ v, p v) * codeEntropy (fun v => p v / ∑ j, p j)

/-- In an array p u v, u denotes the conditioning coordinate. -/
def condCodeEntropy (p : U → V → ℝ) : ℝ := ∑ u, codeRowEntropy (p u)

theorem codeEntropy_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (h1 : (∑ v, p v) = 1) :
    0 ≤ codeEntropy p := by
  refine sum_nonneg fun v hv => negMulLog_nonneg (hp v) ?_
  exact (single_le_sum (fun i _ => hp i) hv).trans_eq h1

theorem codeRowEntropy_nonneg {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    0 ≤ codeRowEntropy p := by
  have hm : 0 ≤ ∑ v, p v := sum_nonneg fun v _ => hp v
  refine mul_nonneg hm (sum_nonneg fun v hv =>
    negMulLog_nonneg (div_nonneg (hp v) hm) ?_)
  exact div_le_one_of_le₀ (single_le_sum (fun i _ => hp i) hv) hm

theorem codeRowEntropy_of_sum_one {p : V → ℝ} (h1 : (∑ v, p v) = 1) :
    codeRowEntropy p = codeEntropy p := by simp [codeRowEntropy, h1]

theorem codeEntropy_eq_row {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) :
    codeEntropy p = negMulLog (∑ v, p v) + codeRowEntropy p := by
  let m := ∑ v, p v
  by_cases hm : m = 0
  · have hz : ∀ v, p v = 0 :=
      fun v => (sum_eq_zero_iff_of_nonneg (fun v _ => hp v)).mp hm v (mem_univ _)
    simp [codeRowEntropy, codeEntropy, hz]
  have he (v : V) : negMulLog (p v) =
      p v / m * negMulLog m + m * negMulLog (p v / m) := by
    rw [← negMulLog_mul, mul_div_cancel₀ _ hm]
  have h1 : (∑ v, p v / m) = 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hm
  unfold codeEntropy
  simp_rw [he]
  rw [sum_add_distrib, ← sum_mul, h1, one_mul, ← mul_sum]
  rfl

/-- Finite chain rule, also valid for a non-normalized array. -/
theorem codeEntropy_chain {p : U → V → ℝ} (hp : ∀ u v, 0 ≤ p u v) :
    (∑ u, codeEntropy (p u)) =
      codeEntropy (fun u => ∑ v, p u v) + condCodeEntropy p := by
  unfold codeEntropy condCodeEntropy
  rw [← sum_add_distrib]
  exact sum_congr rfl fun u _ => codeEntropy_eq_row (hp u)

/-- Concavity on finite probability vectors by Jensen's inequality. -/
theorem codeEntropy_mixture {s : Finset I} {w : I → ℝ} {p : I → V → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (hp : ∀ i ∈ s, ∀ v, 0 ≤ p i v) :
    (∑ i ∈ s, w i * codeEntropy (p i)) ≤ codeEntropy (fun v => ∑ i ∈ s, w i * p i v) := by
  simp only [codeEntropy, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  simpa only [smul_eq_mul] using concaveOn_negMulLog.le_map_sum
    (p := fun i => p i v) hw h1 (fun i hi => hp i hi v)

/-- Concavity of a row's contribution. The mixing weights for the
normalized rows are proportional to both the original weight and the
mass of that row. Neither need be strictly positive. -/
theorem codeRowEntropy_mixture {s : Finset I} {w : I → ℝ} {p : I → V → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, ∀ v, 0 ≤ p i v) :
    (∑ i ∈ s, w i * codeRowEntropy (p i)) ≤
      codeRowEntropy (fun v => ∑ i ∈ s, w i * p i v) := by
  let m i := ∑ v, p i v
  let M := ∑ i ∈ s, w i * m i
  let q i v := p i v / m i
  have hm (i) (hi : i ∈ s) : 0 ≤ m i := sum_nonneg fun v _ => hp i hi v
  have hwm (i) (hi : i ∈ s) : 0 ≤ w i * m i := mul_nonneg (hw i hi) (hm i hi)
  have hM : 0 ≤ M := sum_nonneg hwm
  have hmass : (∑ v, ∑ i ∈ s, w i * p i v) = M := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm
  change (∑ i ∈ s, w i * (m i * codeEntropy (q i))) ≤ _
  rw [codeRowEntropy, hmass]
  simp_rw [← mul_assoc]
  rcases hM.eq_or_lt with hz | hpos
  · have hzero := (sum_eq_zero_iff_of_nonneg hwm).mp hz.symm
    rw [← hz, zero_mul, sum_eq_zero]
    intro i hi
    rw [hzero i hi, zero_mul]
  let W i := w i * m i / M
  have hW (i) (hi : i ∈ s) : 0 ≤ W i := div_nonneg (hwm i hi) hpos.le
  have h1 : (∑ i ∈ s, W i) = 1 := by
    simp only [W, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hpos.ne'
  have hpq (i) (hi : i ∈ s) (v) : m i * q i v = p i v := by
    by_cases h : m i = 0
    · have hz := (sum_eq_zero_iff_of_nonneg (fun v _ => hp i hi v)).mp h v (mem_univ v)
      rw [h, zero_mul, hz]
    exact mul_div_cancel₀ _ h
  have he : (fun v => ∑ i ∈ s, W i * q i v) =
      (fun v => (∑ i ∈ s, w i * p i v) / M) := by
    funext v
    rw [div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    unfold W
    rw [← hpq i hi]
    ring
  have hj := codeEntropy_mixture hW h1
    (p := q) (fun i hi v => div_nonneg (hp i hi v) (hm i hi))
  rw [he] at hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hpos.le)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [← mul_assoc, show M * W i = w i * m i from mul_div_cancel₀ _ hpos.ne']

/-- Conditional entropy is concave in the joint array. In this
homogeneous formulation even the weights need not sum to one. -/
theorem condCodeEntropy_mixture {s : Finset I} {w : I → ℝ} {p : I → U → V → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hp : ∀ i ∈ s, ∀ u v, 0 ≤ p i u v) :
    (∑ i ∈ s, w i * condCodeEntropy (p i)) ≤
      condCodeEntropy (fun u v => ∑ i ∈ s, w i * p i u v) := by
  simp only [condCodeEntropy, mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun u _ =>
    codeRowEntropy_mixture (p := fun i => p i u) hw (fun i hi => hp i hi u)

/-- Conditioning cannot increase entropy. -/
theorem condCodeEntropy_le {p : U → V → ℝ}
    (hp : ∀ u v, 0 ≤ p u v) (h1 : (∑ u, ∑ v, p u v) = 1) :
    condCodeEntropy p ≤ codeEntropy (fun v => ∑ u, p u v) := by
  have h := codeRowEntropy_mixture (s := univ) (w := fun _ => 1) (p := p)
    (fun _ _ => zero_le_one) (fun u _ => hp u)
  simp only [one_mul] at h
  rw [sum_comm] at h1
  exact h.trans_eq (codeRowEntropy_of_sum_one h1)

/-- Joint entropy is bounded by the sum of the marginal entropies. -/
theorem codeEntropy_subadditive {p : U → V → ℝ}
    (hp : ∀ u v, 0 ≤ p u v) (h1 : (∑ u, ∑ v, p u v) = 1) :
    (∑ u, codeEntropy (p u)) ≤ codeEntropy (fun u => ∑ v, p u v) +
      codeEntropy (fun v => ∑ u, p u v) := by
  rw [codeEntropy_chain hp]
  exact add_le_add_right (condCodeEntropy_le hp h1) _

/-- A deterministic conditioning coordinate costs no entropy. -/
theorem condCodeEntropy_of_fixed {p : U → V → ℝ} {q : V → ℝ} {b : U}
    (h1 : (∑ v, q v) = 1) (hat : ∀ v, p b v = q v)
    (hoff : ∀ u, u ≠ b → ∀ v, p u v = 0) : condCodeEntropy p = codeEntropy q := by
  rw [condCodeEntropy, sum_eq_single b, show p b = q from funext hat]
  · exact codeRowEntropy_of_sum_one h1
  · intro u _ hu
    simp [codeRowEntropy, hoff u hu]
  · simp

/-- Averaging conditional entropies before taking an empirical
mixture cannot exceed the conditional entropy of the mixture. -/
theorem condCodeEntropy_average {N : ℕ} {p : ℕ → U → V → ℝ}
    (hp : ∀ i < N, ∀ u v, 0 ≤ p i u v) :
    (∑ i ∈ range N, condCodeEntropy (p i)) / N ≤
      condCodeEntropy (fun u v => (∑ i ∈ range N, p i u v) / N) := by
  have h := condCodeEntropy_mixture (s := range N) (w := fun _ => (N : ℝ)⁻¹)
    (p := p) (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))
    (fun i hi => hp i (mem_range.mp hi))
  simpa only [div_eq_mul_inv, sum_mul, mul_comm (N : ℝ)⁻¹] using h

/-- The empirical-mixture inequality after (E5), when each summand
lies over a single (possibly time-dependent) base code. -/
theorem codeEntropy_le_empirical {N : ℕ} {p : ℕ → U → V → ℝ} {q : ℕ → V → ℝ} {b : ℕ → U}
    (hq : ∀ i < N, ∀ v, 0 ≤ q i v) (h1 : ∀ i < N, (∑ v, q i v) = 1)
    (hat : ∀ i < N, ∀ v, p i (b i) v = q i v)
    (hoff : ∀ i < N, ∀ u, u ≠ b i → ∀ v, p i u v = 0) :
    (∑ i ∈ range N, codeEntropy (q i)) / N ≤
      condCodeEntropy (fun u v => (∑ i ∈ range N, p i u v) / N) := by
  have hp (i) (hi : i < N) (u v) : 0 ≤ p i u v := by
    by_cases h : u = b i
    · rw [h, hat i hi]
      exact hq i hi v
    · rw [hoff i hi u h]
  refine le_trans (le_of_eq ?_) (condCodeEntropy_average hp)
  congr 1
  exact sum_congr rfl fun i hi => (condCodeEntropy_of_fixed (h1 i (mem_range.mp hi))
    (hat i (mem_range.mp hi)) (hoff i (mem_range.mp hi))).symm

/-- The atom probability cap before (E5) implies the entropy lower
bound, even if some of the atoms have zero mass. -/
theorem le_codeEntropy_of_cap {p : V → ℝ} {r : ℝ} (hp : ∀ v, 0 ≤ p v) (h1 : (∑ v, p v) = 1)
    (hcap : ∀ v, p v ≤ exp (-r)) : r ≤ codeEntropy p := by
  calc
    r = ∑ v, p v * r := by rw [← sum_mul, h1, one_mul]
    _ ≤ codeEntropy p := by
      refine sum_le_sum fun v _ => ?_
      rcases (hp v).eq_or_lt with hz | hpos
      · simp [← hz]
      have hlog := (Real.log_le_iff_le_exp hpos).mpr (hcap v)
      rw [negMulLog, neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) hpos.le

open Filter
open scoped Topology

/-- Finite conditional entropy passes to limits of joint cell
probabilities, even when a conditioning cell disappears. -/
theorem tendsto_condCodeEntropy {l : Filter I} {p : I → U → V → ℝ} {q : U → V → ℝ}
    (hp : ∀ i u v, 0 ≤ p i u v) (hq : ∀ u v, 0 ≤ q u v)
    (ht : ∀ u v, Tendsto (fun i => p i u v) l (𝓝 (q u v))) :
    Tendsto (fun i => condCodeEntropy (p i)) l (𝓝 (condCodeEntropy q)) := by
  have he {a : U → V → ℝ} (ha : ∀ u v, 0 ≤ a u v) :
      condCodeEntropy a = (∑ u, codeEntropy (a u)) - codeEntropy (fun u => ∑ v, a u v) := by
    rw [codeEntropy_chain ha, add_sub_cancel_left]
  simp_rw [he (hp _), he hq, codeEntropy]
  exact (tendsto_finsetSum _ (fun u _ => tendsto_finsetSum _ fun v _ =>
      (continuous_negMulLog.tendsto _).comp (ht u v))).sub
    (tendsto_finsetSum _ fun u _ => (continuous_negMulLog.tendsto _).comp
      (tendsto_finsetSum _ fun v _ => ht u v))

end CriticalAMO
