module

public import AA_HarperGrowth
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Perturbed derivative blocks on a chart

The local difference of two trajectories is a vector, not an operator.
We use a mean-value remainder estimate directly on that vector, so no
measurable choice of perturbed matrices is required.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordered derivative product starting at time i. -/
def derivativeBlock (A : ℕ → E →L[ℝ] E) (i : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | k + 1 => (A (i + k)).comp (derivativeBlock A i k)

/-- The upper bound on the norm of a perturbed block in (H9). -/
def perturbedBlockBound (A : ℕ → E →L[ℝ] E) (η : ℝ) (i k : ℕ) : ℝ :=
  ‖derivativeBlock A i k‖ + ((1 + η) ^ k - 1) * ∏ t ∈ Finset.range k, ‖A (i + t)‖

private theorem norm_le_step {x y : E} {A : E →L[ℝ] E} {η : ℝ}
    (herr : ‖y - A x‖ ≤ η * ‖A‖ * ‖x‖) : ‖y‖ ≤ (1 + η) * ‖A‖ * ‖x‖ := by
  refine (norm_le_norm_sub_add _ (A x)).trans ((add_le_add herr (A.le_opNorm x)).trans ?_)
  exact le_of_eq (by ring)

private theorem norm_and_error_of_perturbation
    {A : ℕ → E →L[ℝ] E} {d : ℕ → E} {i k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ t, t < k →
      ‖d (i + t + 1) - A (i + t) (d (i + t))‖ ≤ η * ‖A (i + t)‖ * ‖d (i + t)‖) :
    ‖d (i + k)‖ ≤ (1 + η) ^ k * (∏ t ∈ Finset.range k, ‖A (i + t)‖) * ‖d i‖ ∧
    ‖d (i + k) - derivativeBlock A i k (d i)‖ ≤
      ((1 + η) ^ k - 1) * (∏ t ∈ Finset.range k, ‖A (i + t)‖) * ‖d i‖ := by
  induction k with
  | zero => simp [derivativeBlock]
  | succ k ih =>
    obtain ⟨hn, he⟩ := ih (fun t ht => herr t (by omega))
    have hs := herr k (Nat.lt_succ_self _)
    rw [Nat.add_succ, derivativeBlock, ContinuousLinearMap.comp_apply, Finset.prod_range_succ,
      pow_succ]
    constructor
    · refine (norm_le_step hs).trans ((mul_le_mul_of_nonneg_left hn
        (mul_nonneg (add_nonneg zero_le_one hη) (norm_nonneg _))).trans ?_)
      exact le_of_eq (by ring)
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (A (i + k) (d (i + k))) _).trans ?_
      rw [← map_sub]
      have he' := ((A (i + k)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left he (norm_nonneg _))
      have hn' := hs.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hη (norm_nonneg _)))
      exact (add_le_add hn' he').trans (le_of_eq (by ring))

/-- Vector perturbation estimate for a noncommuting derivative block.
Only the error of the actual displacement vector is needed at each step. -/
theorem norm_le_perturbedBlockBound
    {A : ℕ → E →L[ℝ] E} {d : ℕ → E} {i k : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (herr : ∀ t, t < k →
      ‖d (i + t + 1) - A (i + t) (d (i + t))‖ ≤ η * ‖A (i + t)‖ * ‖d (i + t)‖) :
    ‖d (i + k)‖ ≤ perturbedBlockBound A η i k * ‖d i‖ := by
  have he := (norm_and_error_of_perturbation hη herr).2
  refine (norm_le_norm_sub_add _ (derivativeBlock A i k (d i))).trans ?_
  refine (add_le_add he ((derivativeBlock A i k).le_opNorm _)).trans ?_
  rw [perturbedBlockBound, add_mul, add_comm]

open MeasureTheory
open scoped ENNReal

variable {X Y Z : Type*} [EMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Z]
  {μ : Measure Y} {π : Y → X} {v : ℕ → X → Z} {χ : ℝ}

/-- Pointwise chart hypotheses for the derivative version of (H3).
The reference projected orbit x stays within the inner half of each
chart. The neighboring chart orbit y only needs to satisfy the update
while close to x. The charts may be rescaled to dominate ambient
distances by coordinate distances. -/
def LocalDerivativeExpansion (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Y → X) (v : ℕ → X → Z) (b : ℝ) (z : Y) : Prop :=
  ∃ (k m : ℕ) (η u c : ℝ) (r : ℕ → ℝ) (A : ℕ → E →L[ℝ] E)
      (F : ℕ → E → E) (x : ℕ → E),
    0 < k ∧ 0 < η ∧ 0 ≤ u ∧ u < b ∧ TemperedRadius r ∧
    Tendsto (fun i : ℕ => Real.log (max 1 ‖A i‖) / i) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, Real.log (max 1 (perturbedBlockBound A η i k))) ≤ k * (u * n)) ∧
    (∀ i, ‖x i‖ < r i ∧ x (i + 1) = F i (x i)) ∧
    (∀ i, ∀ w ∈ ball (0 : E) (2 * r i), DifferentiableAt ℝ (F i) w ∧
      ‖fderiv ℝ (F i) w - A i‖ ≤ η * ‖A i‖) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z',
      edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
      (∀ i, i < m → dist (v i (π z)) (v i (π z')) < δ) ∧
      ∃ y : ℕ → E, ‖y 0 - x 0‖ ≤ Real.exp (c - b * n) ∧
        ∀ i, ‖y i - x i‖ < r i → y (i + 1) = F i (y i) ∧
          dist (v (m + i) (π z)) (v (m + i) (π z')) ≤ ‖y i - x i‖

def DerivativeOrbitBounds (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Y) (π : Y → X) (v : ℕ → X → Z) (χ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ z ∂μ, LocalDerivativeExpansion E π v (χ + ε) z

/-- Use the mean value inequality on actual pairs in each chart and
then the vector perturbation estimate. All distortion estimates apply
only in the tube, as required for the subsequent bootstrap. -/
theorem orbitBlockBounds_of_derivative (hc : DerivativeOrbitBounds E μ π v χ) :
    OrbitBlockBounds μ π v χ := by
  intro ε hε
  filter_upwards [hc ε hε] with z hz
  obtain ⟨k, m, η, u, c, r, A, F, x, hk, hη, hu, hub, hr, hA, hmean, hx, hf, hlocal⟩ := hz
  let a : ℕ → ℝ := fun i => Real.log (1 + η) + Real.log (max 1 ‖A i‖)
  let g : ℕ → ℝ := fun i => Real.log (max 1 (perturbedBlockBound A η i k))
  refine ⟨k, m, a, g, r, u, c, hk, hu, hub, ?_, ?_, ?_, hmean, hr, ?_⟩
  · intro i
    exact add_nonneg (Real.log_nonneg (le_add_of_nonneg_right hη.le))
      (Real.log_nonneg (le_max_left _ _))
  · simpa [a, add_div] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (1 + η))).add hA
  · exact fun i => Real.log_nonneg (le_max_left _ _)
  intro δ hδ
  filter_upwards [hlocal δ hδ] with n hn
  intro z' hz'
  obtain ⟨hpre, y, h0, hy⟩ := hn z' hz'
  let d : ℕ → E := fun i => y i - x i
  have herr (i : ℕ) (hi : ‖d i‖ < r i) :
      ‖d (i + 1) - A i (d i)‖ ≤ η * ‖A i‖ * ‖d i‖ := by
    have hxi := (hx i).1
    have hxB : x i ∈ ball (0 : E) (2 * r i) := by
      rw [mem_ball, dist_zero_right]
      linarith [norm_nonneg (x i)]
    have hyB : y i ∈ ball (0 : E) (2 * r i) := by
      rw [mem_ball, dist_zero_right]
      change ‖y i - x i‖ < r i at hi
      linarith [norm_le_norm_sub_add (y i) (x i)]
    dsimp only [d]
    rw [(hy i hi).1, (hx i).2]
    exact (convex_ball (0 : E) _).norm_image_sub_le_of_norm_fderiv_le'
      (fun w hw => (hf i w hw).1) (fun w hw => (hf i w hw).2) hxB hyB
  refine ⟨hpre, fun i => ‖d i‖, h0, ?_, ?_, fun i hi => (hy i hi).2⟩
  · intro i hi
    refine (norm_le_step (herr i hi)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hη' := add_pos zero_lt_one hη
    dsimp only [a]
    rw [Real.exp_add, Real.exp_log hη', Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hη'.le
  · intro i hi
    have hk' := norm_le_perturbedBlockBound (A := A) (d := d) (i := i) (k := k) hη.le
      (fun t ht => herr _ (hi t ht))
    refine hk'.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    dsimp only [g]
    rw [Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _

end CriticalAMO
