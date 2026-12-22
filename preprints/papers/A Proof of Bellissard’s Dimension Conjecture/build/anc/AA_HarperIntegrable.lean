module

public import AA_HarperDerivative
public import AA_Birkhoff
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integrable logarithmic cocycles and derivative block bounds -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {A : Ω → E →L[ℝ] E}

/-- Positive logarithm of the norm of a single derivative. -/
def logStep (A : Ω → E →L[ℝ] E) (x : Ω) : ℝ := Real.log (max 1 ‖A x‖)

/-- Nonnegative perturbed block log-cost. At zero perturbation this is
the positive logarithm of the actual ordered product norm. -/
def blockLog (T : Ω → Ω) (A : Ω → E →L[ℝ] E) (k : ℕ) (η : ℝ) (x : Ω) : ℝ :=
  Real.log (max 1 (perturbedBlockBound (fun i => A (T^[i] x)) η 0 k))

private theorem norm_derivativeBlock_le (A : ℕ → E →L[ℝ] E) (k : ℕ) :
    ‖derivativeBlock A 0 k‖ ≤ ∏ i ∈ Finset.range k, ‖A i‖ := by
  induction k with
  | zero =>
    rw [derivativeBlock, Finset.prod_range_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [derivativeBlock, Nat.zero_add, Finset.prod_range_succ, mul_comm]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

omit [MeasurableSpace Ω] in
/-- A single integrable majorant works for every perturbation at most one. -/
theorem blockLog_le_birkhoffSum
    (T : Ω → Ω) (A : Ω → E →L[ℝ] E) (k : ℕ) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 1) (x : Ω) :
    blockLog T A k η x ≤ k * Real.log 2 + birkhoffSum T (logStep A) k x := by
  let B : ℕ → E →L[ℝ] E := fun i => A (T^[i] x)
  have h2 : (0 : ℝ) < 2 := by norm_num
  apply (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).2
  refine max_le (Real.one_le_exp_iff.mpr ?_) ?_
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))
      (Finset.sum_nonneg (fun i _ => Real.log_nonneg (le_max_left _ _)))
  rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_log h2, birkhoffSum, Real.exp_sum]
  have hprod : (∏ i ∈ Finset.range k, ‖B i‖) ≤
      ∏ i ∈ Finset.range k, Real.exp (logStep A (T^[i] x)) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
    rw [logStep, Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    exact le_max_right _ _
  calc
    perturbedBlockBound B η 0 k ≤ (1 + η) ^ k * ∏ i ∈ Finset.range k, ‖B i‖ := by
      simp only [perturbedBlockBound, Nat.zero_add]
      linarith [norm_derivativeBlock_le B k]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (add_nonneg zero_le_one hη) (by linarith) k)
      hprod (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (pow_nonneg h2.le _)

theorem measurable_blockLog (hT : Measurable T) (hA : StronglyMeasurable A)
    (k : ℕ) (η : ℝ) : Measurable (blockLog T A k η) := by
  have hB (i : ℕ) : StronglyMeasurable (fun x => A (T^[i] x)) :=
    hA.comp_measurable (hT.iterate i)
  have hprod (n : ℕ) : StronglyMeasurable
      (fun x => derivativeBlock (fun i => A (T^[i] x)) 0 n) := by
    induction n with
    | zero => exact stronglyMeasurable_const
    | succ n ih =>
      have hcomp : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => p.1.comp p.2) :=
        continuous_fst.clm_comp continuous_snd
      exact hcomp.comp_stronglyMeasurable ((hB (0 + n)).prodMk ih)
  have hnorms : Measurable (fun x => ∏ i ∈ Finset.range k, ‖A (T^[0 + i] x)‖) :=
    Finset.measurable_prod _ fun i _ => (hB (0 + i)).norm.measurable
  exact (measurable_const.max ((hprod k).norm.measurable.add
    (measurable_const.mul hnorms))).log

theorem integrable_blockLog [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hA : StronglyMeasurable A) (h6 : Integrable (logStep A) μ)
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Integrable (blockLog T A k η) μ := by
  have hbound := (integrable_const (μ := μ) ((k : ℝ) * Real.log 2)).add
    (integrable_birkhoffSum (n := k) hT h6)
  refine hbound.mono' (measurable_blockLog hT.measurable hA k η).aestronglyMeasurable ?_
  filter_upwards with x
  have hp : 0 ≤ blockLog T A k η x := Real.log_nonneg (le_max_left _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact blockLog_le_birkhoffSum T A k hη hη' x

/-- Dominated convergence selects perturbations from the fixed sequence
`1 / (n + 1)`; no uniform bound on the derivative cocycle is needed. -/
theorem tendsto_integral_blockLog
    [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ) (hA : StronglyMeasurable A)
    (h6 : Integrable (logStep A) μ) (k : ℕ) :
    Tendsto (fun n : ℕ => ∫ x, blockLog T A k (1 / (n + 1 : ℝ)) x ∂μ) atTop
      (𝓝 (∫ x, blockLog T A k 0 x ∂μ)) := by
  have hbound := (integrable_const (μ := μ) ((k : ℝ) * Real.log 2)).add
    (integrable_birkhoffSum (n := k) hT h6)
  refine tendsto_integral_of_dominated_convergence _
    (fun n => (measurable_blockLog hT.measurable hA k _).aestronglyMeasurable) hbound ?_ ?_
  · intro n
    filter_upwards with x
    have hp : 0 ≤ blockLog T A k (1 / (n + 1 : ℝ)) x := Real.log_nonneg (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg hp]
    exact blockLog_le_birkhoffSum T A k (by positivity)
      (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by positivity)) x
  · filter_upwards with x
    have hc : Continuous (fun η => blockLog T A k η x) := by
      unfold blockLog perturbedBlockBound
      apply Continuous.log
      · fun_prop
      · exact fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'
    exact (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat

/-- Pointwise conclusions on the cocycle needed after an arbitrary
finite prefix. This property belongs to a single orbit, so it can be
passed to conditional fibers by disintegration. -/
def BlockLogRates (A : ℕ → E →L[ℝ] E) (k : ℕ) (η u : ℝ) : Prop :=
  Tendsto (fun i : ℕ => Real.log (max 1 ‖A i‖) / i) atTop (𝓝 0) ∧
  ∀ᶠ n : ℕ in atTop,
    (∑ i ∈ Finset.range n, Real.log (max 1 (perturbedBlockBound A η i k))) ≤ k * (u * n)

private theorem derivativeBlock_shift (B : ℕ → E →L[ℝ] E) (i k : ℕ) :
    derivativeBlock (fun t => B (i + t)) 0 k = derivativeBlock B i k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [derivativeBlock, ih, Nat.zero_add]

omit [MeasurableSpace Ω] in
theorem blockLog_iterate (T : Ω → Ω) (A : Ω → E →L[ℝ] E)
    (k : ℕ) (η : ℝ) (x : Ω) (i : ℕ) :
    blockLog T A k η (T^[i] x) =
      Real.log (max 1 (perturbedBlockBound (fun t => A (T^[t] x)) η i k)) := by
  have he : (fun t => A (T^[t] (T^[i] x))) = (fun t => A (T^[i + t] x)) := by
    funext t
    rw [Nat.add_comm i t, Function.iterate_add_apply]
  rw [blockLog, he, perturbedBlockBound, perturbedBlockBound,
    derivativeBlock_shift (fun t => A (T^[t] x))]
  simp only [Nat.zero_add]

/-- Pick a perturbation from a countable sequence, then apply the real
pointwise ergodic theorem to all finite shifts of the same typical orbit. -/
theorem ae_block_rates_of_integral_gap
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hA : StronglyMeasurable A)
    (h6 : Integrable (logStep A) μ) {k : ℕ} {u : ℝ}
    (hgap : (∫ x, blockLog T A k 0 x ∂μ) < k * u) :
    ∃ j : ℕ, ∀ᵐ x ∂μ, ∀ m : ℕ,
      BlockLogRates (fun i => A (T^[m + i] x)) k (1 / (j + 1 : ℝ)) u := by
  obtain ⟨j, hj⟩ :=
    ((tendsto_integral_blockLog hT.toMeasurePreserving hA h6 k).eventually
      (gt_mem_nhds hgap)).exists
  let η := 1 / (j + 1 : ℝ)
  have hint : Integrable (blockLog T A k η) μ :=
    integrable_blockLog hT.toMeasurePreserving hA h6 k (by unfold η; positivity)
      (div_le_one_of_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg j)) (by positivity))
  have hall : ∀ᵐ x ∂μ, BlockLogRates (fun i => A (T^[i] x)) k η u := by
    filter_upwards [ae_tendsto_orbit_div hT h6,
      ae_eventually_birkhoffSum_div_lt hT hint] with x hx hx'
    refine ⟨hx, ?_⟩
    filter_upwards [hx' _ hj, eventually_gt_atTop 0] with n hn hn'
    have hb := (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn
    rw [mul_assoc] at hb
    simp only [birkhoffSum, blockLog_iterate] at hb
    exact hb.le
  refine ⟨j, ae_all_iff.mpr fun m => ?_⟩
  filter_upwards [(hT.toMeasurePreserving.iterate m).quasiMeasurePreserving.ae hall] with x hx
  have he : (fun i => A (T^[m + i] x)) = (fun i => A (T^[i] (T^[m] x))) := by
    funext i
    rw [Nat.add_comm m i, Function.iterate_add_apply]
  rw [he]
  exact hx

/-- Countable block rates after all finite shifts, at every positive
precision. This is a property of one derivative sequence. -/
def OrbitLogRates (B : ℕ → E →L[ℝ] E) (χ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (k j : ℕ) (u : ℝ), 0 < k ∧ 0 ≤ u ∧ u < χ + ε ∧
    ∀ m : ℕ, BlockLogRates (fun i => B (m + i)) k (1 / (j + 1 : ℝ)) u

/-- H6 and the integral upper approximation in H8 imply all the
pointwise block rates simultaneously. We need neither a pointwise
subadditive theorem nor ergodicity of the powers of T. -/
theorem ae_orbitLogRates_of_integrable
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hA : StronglyMeasurable A)
    (h6 : Integrable (logStep A) μ) {χ : ℝ} (hχ : 0 ≤ χ)
    (h8 : ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
      (∫ x, Real.log (max 1 ‖derivativeBlock (fun i => A (T^[i] x)) 0 k‖) ∂μ) < k * (χ + ε)) :
    ∀ᵐ x ∂μ, OrbitLogRates (fun i => A (T^[i] x)) χ := by
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hall (l : ℕ) : ∀ᵐ x ∂μ, ∃ k j : ℕ, 0 < k ∧ ∀ m : ℕ,
      BlockLogRates (fun i => A (T^[m + i] x)) k (1 / (j + 1 : ℝ)) (χ + ε l) := by
    obtain ⟨k, hk, hgap⟩ := h8 (ε l) (hε l)
    have hgap' : (∫ x, blockLog T A k 0 x ∂μ) < k * (χ + ε l) := by
      simpa [blockLog, perturbedBlockBound] using hgap
    obtain ⟨j, hj⟩ := ae_block_rates_of_integral_gap hT hA h6 hgap'
    filter_upwards [hj] with x hx
    exact ⟨k, j, hk, hx⟩
  filter_upwards [ae_all_iff.mpr hall] with x hx
  intro δ hδ
  obtain ⟨l, hl⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists
  obtain ⟨k, j, hk, hkj⟩ := hx l
  exact ⟨k, j, χ + ε l, hk, add_nonneg hχ (hε l).le, add_lt_add_right hl _, hkj⟩

variable {X Y Z : Type*} [EMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Z]
  {ν : Measure Y} {π : Y → X} {v : ℕ → X → Z} {χ : ℝ} {B : Y → ℕ → E →L[ℝ] E}

/-- Geometric hypotheses on a fiber, independent of Birkhoff averages.
For each prescribed tolerance one may discard a different finite prefix. -/
def DerivativeCharts (π : Y → X) (v : ℕ → X → Z) (B : ℕ → E →L[ℝ] E) (z : Y) : Prop :=
  ∀ j : ℕ, ∃ (m : ℕ) (c : ℝ) (r : ℕ → ℝ) (F : ℕ → E → E) (x : ℕ → E),
    TemperedRadius r ∧
    (∀ i, ‖x i‖ < r i ∧ x (i + 1) = F i (x i)) ∧
    (∀ i, ∀ w ∈ ball (0 : E) (2 * r i), DifferentiableAt ℝ (F i) w ∧
      ‖fderiv ℝ (F i) w - B (m + i)‖ ≤ 1 / (j + 1 : ℝ) * ‖B (m + i)‖) ∧
    ∀ b δ : ℝ, 0 < b → 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z',
      edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
      (∀ i, i < m → dist (v i (π z)) (v i (π z')) < δ) ∧
      ∃ y : ℕ → E, ‖y 0 - x 0‖ ≤ Real.exp (c - b * n) ∧
        ∀ i, ‖y i - x i‖ < r i → y (i + 1) = F i (y i) ∧
          dist (v (m + i) (π z)) (v (m + i) (π z')) ≤ ‖y i - x i‖

/-- Combine the pointwise log rates on one conditional fiber with
the geometric chart information on that same fiber. -/
theorem derivativeOrbitBounds_of_charts
    (hrates : ∀ᵐ z ∂ν, OrbitLogRates (B z) χ)
    (hcharts : ∀ᵐ z ∂ν, DerivativeCharts π v (B z) z) :
    DerivativeOrbitBounds E ν π v χ := by
  intro ε hε
  filter_upwards [hrates, hcharts] with z hz hc
  obtain ⟨k, j, u, hk, hu, hu', hkj⟩ := hz ε hε
  obtain ⟨m, c, r, F, x, hr, hx, hf, hlocal⟩ := hc j
  obtain ⟨ha, hg⟩ := hkj m
  exact ⟨k, m, 1 / (j + 1 : ℝ), u, c, r, fun i => B z (m + i), F, x, hk,
    by positivity, hu, hu', hr, ha, hg, hx, hf, fun δ hδ => hlocal _ δ (hu.trans_lt hu') hδ⟩

end CriticalAMO
