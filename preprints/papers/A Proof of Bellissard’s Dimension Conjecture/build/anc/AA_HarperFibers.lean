module

public import AA_HarperIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional fibers and local Hölder charts -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Metric
open scoped Topology ENNReal

variable {Ω W Y : Type*} [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace Y]
  {μ : Measure Ω} {ν : Measure W} {ρ : W → Measure Y} {ι : W → Y → Ω}

/-- The disintegration identity on measurable subsets. No absolute
continuity of the individual fiber measures with respect to μ is required. -/
def FiberDecomposition (μ : Measure Ω) (ν : Measure W) (ρ : W → Measure Y)
    (ι : W → Y → Ω) : Prop :=
  ∀ S : Set Ω, MeasurableSet S →
    Measurable (fun w => ρ w (ι w ⁻¹' S)) ∧
    μ S = ∫⁻ w, ρ w (ι w ⁻¹' S) ∂ν

/-- Pass a full-measure property to the conditional fibers. The
property itself need not be measurable. -/
theorem FiberDecomposition.ae_fiber
    (h : FiberDecomposition μ ν ρ ι) {P : Ω → Prop} (hp : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, P (ι w z) := by
  obtain ⟨S, hsub, hS, hzero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  obtain ⟨hm, heq⟩ := h S hS
  have hz := (lintegral_eq_zero_iff hm).mp (heq.symm.trans hzero)
  filter_upwards [hz] with w hw
  exact ae_iff.mpr (measure_mono_null (fun z hbad => hsub hbad) hw)

variable {E X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [EMetricSpace X] [PseudoMetricSpace Z]

/-- Geometric data on a single orbit before selecting a derivative
tolerance. The projected reference orbit approaches the chart center
exponentially. A neighboring coordinate orbit is only used inside the chart. -/
def HolderOrbitCharts (π : Y → X) (v : ℕ → X → Z) (A : ℕ → E →L[ℝ] E)
    (R K : ℕ → ℝ) (z : Y) : Prop :=
  ∃ (ζ κ : ℝ) (F : ℕ → E → E) (x : ℕ → E),
    0 < ζ ∧ 0 < κ ∧ (∀ i, 0 < R i) ∧
    (∀ᶠ i : ℕ in atTop, ‖x i‖ ≤ Real.exp (-κ * i) ∧ x (i + 1) = F i (x i)) ∧
    (∀ i, ∀ w ∈ ball (0 : E) (R i), DifferentiableAt ℝ (F i) w ∧
      ‖fderiv ℝ (F i) w - A i‖ ≤ K i * ‖w‖ ^ ζ * ‖A i‖) ∧
    ∀ m : ℕ, ∃ c : ℝ, ∀ b δ : ℝ, 0 < b → 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z',
      edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
      (∀ i, i < m → dist (v i (π z)) (v i (π z')) < δ) ∧
      ∃ y : ℕ → E, ‖y 0 - x m‖ ≤ Real.exp (c - b * n) ∧
        ∀ i, ‖y i‖ < R (m + i) → y (i + 1) = F (m + i) (y i) ∧
          dist (v (m + i) (π z)) (v (m + i) (π z')) ≤ ‖y i - x (m + i)‖

/-- Shifting by a fixed prefix and halving the radius preserves tempering. -/
theorem TemperedRadius.shift_half {r : ℕ → ℝ} (h : TemperedRadius r) (m : ℕ) :
    TemperedRadius (fun i => r (m + i) / 2) := by
  intro η hη
  obtain ⟨A, hA⟩ := h η hη
  refine ⟨A + η * m + Real.log 2, fun i => ?_⟩
  have he : -(A + η * m + Real.log 2) - η * i =
      -A - η * ((m + i : ℕ) : ℝ) - Real.log 2 := by
    rw [Nat.cast_add]
    ring
  rw [he, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (hA _) (by norm_num)

/-- Exponential tracking eventually enters the inner half of a
tempered tube. -/
theorem TemperedRadius.eventually_exp_lt_half {r : ℕ → ℝ} (h : TemperedRadius r)
    {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ i : ℕ in atTop, Real.exp (-κ * i) < r i / 2 := by
  obtain ⟨A, hA⟩ := h (κ / 2) (half_pos hκ)
  have ht : ∀ᶠ i : ℕ in atTop, A + Real.log 2 < κ / 2 * i :=
    (Tendsto.const_mul_atTop (half_pos hκ) tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  filter_upwards [ht] with i hi
  refine lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right (hA i) (by norm_num : (0 : ℝ) ≤ 2))
  have he := Real.exp_log (by norm_num : (0 : ℝ) < 2)
  calc
    _ < Real.exp (-A - κ / 2 * i - Real.log 2) := Real.exp_lt_exp.mpr (by linarith)
    _ = _ := by rw [Real.exp_sub, he]

omit [MeasurableSpace Y] in
/-- Relative Hölder distortion and exponentially decaying tracking error
give the chart data used in the derivative block argument. -/
theorem derivativeCharts_of_holderOrbitCharts
    {π : Y → X} {v : ℕ → X → Z} {A : ℕ → E →L[ℝ] E}
    {R K : ℕ → ℝ} {z : Y}
    (hg : HolderOrbitCharts π v A R K z)
    (hr : Tendsto (fun i : ℕ => Real.log (R i) / i) atTop (𝓝 0))
    (hK : Tendsto (fun i : ℕ => Real.log (max 1 (K i)) / i) atTop (𝓝 0)) :
    DerivativeCharts π v A z := by
  obtain ⟨ζ, κ, F, x, hζ, hκ, hR, hx, hf, hlocal⟩ := hg
  intro j
  obtain ⟨r, ht, hρ⟩ := temperedRadius_of_holder_modulus
    (show 0 < 1 / (j + 1 : ℝ) by positivity) hζ hR hr hK
  obtain ⟨m, hm⟩ := eventually_atTop.1 (hx.and (ht.eventually_exp_lt_half hκ))
  obtain ⟨c, hc⟩ := hlocal m
  have hbase (i : ℕ) : ‖x (m + i)‖ < r (m + i) / 2 ∧
      x (m + (i + 1)) = F (m + i) (x (m + i)) := by
    obtain ⟨⟨hx', he⟩, hsmall⟩ := hm (m + i) (by omega)
    exact ⟨hx'.trans_lt hsmall, he⟩
  refine ⟨m, c, fun i => r (m + i) / 2, fun i => F (m + i), fun i => x (m + i),
    ht.shift_half m, hbase, ?_, ?_⟩
  · intro i w hw
    simp only [two_mul, add_halves, mem_ball, dist_zero_right] at hw
    have hR' := hw.trans_le (hρ (m + i)).2.1
    obtain ⟨hd, he⟩ := hf (m + i) w (by simpa only [mem_ball, dist_zero_right] using hR')
    exact ⟨hd, he.trans (mul_le_mul_of_nonneg_right
      ((hρ (m + i)).2.2 _ (norm_nonneg w) hw.le) (norm_nonneg _))⟩
  intro b δ hb hδ
  filter_upwards [hc b δ hb hδ] with n hn
  intro z' hz'
  obtain ⟨hpre, y, h0, hy⟩ := hn z' hz'
  refine ⟨hpre, y, h0, ?_⟩
  intro i hi
  apply hy i
  exact lt_of_lt_of_le (by linarith [(hbase i).1, norm_le_norm_sub_add (y i) (x (m + i))])
    (hρ (m + i)).2.1

/-- Global dynamical assumptions, together with the local chart data
on almost all conditional fibers. Only the ambient system is ergodic. -/
def IntegrableFiberData (μ : Measure Ω) (ν : Measure W) (ρ : W → Measure Y) (ι : W → Y → Ω)
    (T : Ω → Ω) (A : Ω → E →L[ℝ] E) (R K : Ω → ℝ)
    (π : W → Y → X) (v : W → ℕ → X → Z) (χ : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ Ergodic T μ ∧ FiberDecomposition μ ν ρ ι ∧
  StronglyMeasurable A ∧ Integrable (logStep A) μ ∧
  Integrable (fun x => Real.log (R x)) μ ∧
  Integrable (fun x => Real.log (max 1 (K x))) μ ∧
  (∀ ε : ℝ, 0 < ε → ∃ k : ℕ, 0 < k ∧
    (∫ x, Real.log (max 1 ‖derivativeBlock (fun i => A (T^[i] x)) 0 k‖) ∂μ) < k * (χ + ε)) ∧
  ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, HolderOrbitCharts (π w) (v w)
    (fun i => A (T^[i] (ι w z))) (fun i => R (T^[i] (ι w z))) (fun i => K (T^[i] (ι w z))) z

variable {T : Ω → Ω} {A : Ω → E →L[ℝ] E} {R K : Ω → ℝ}
  {π : W → Y → X} {v : W → ℕ → X → Z} {u : W → ℕ → Y → Z} {χ h : ℝ}

/-- Select the blocks on the ambient probability space and transfer
the logarithmic rates to the conditional measures before using the
fiberwise chart estimates. -/
theorem IntegrableFiberData.ae_derivativeOrbitBounds
    (hc : IntegrableFiberData μ ν ρ ι T A R K π v χ) (hχ : 0 ≤ χ) :
    ∀ᵐ w ∂ν, DerivativeOrbitBounds E (ρ w) (π w) (v w) χ := by
  obtain ⟨hprob, hT, hd, hA, h6, hR, hK, h8, hgeom⟩ := hc
  have hlog := hd.ae_fiber (ae_orbitLogRates_of_integrable hT hA h6 hχ h8)
  have hr := hd.ae_fiber (ae_tendsto_orbit_div hT hR)
  have hk := hd.ae_fiber (ae_tendsto_orbit_div hT hK)
  filter_upwards [hlog, hr, hk, hgeom] with w hw hwR hwK hwg
  refine derivativeOrbitBounds_of_charts (B := fun z i => A (T^[i] (ι w z))) hw ?_
  filter_upwards [hwR, hwK, hwg] with z hzR hzK hzg
  exact derivativeCharts_of_holderOrbitCharts hzg hzR hzK

/-- The derivative estimates supply (H3) in the fixed-fiber projection
argument. The grid and orbit tracking conditions remain separate. -/
theorem IntegrableFiberData.ae_orbitProjectionBounds
    (hc : IntegrableFiberData μ ν ρ ι T A R K π v χ) (hχ : 0 ≤ χ)
    (htrack : ∀ᵐ w ∂ν, OrbitTracking (ρ w) (π w) (u w) (v w))
    (hgrid : ∀ᵐ w ∂ν, OrbitGridData (ρ w) (π w) (u w) (v w) h χ) :
    ∀ᵐ w ∂ν, OrbitProjectionBounds (ρ w) (π w) (u w) (v w) h χ := by
  filter_upwards [hc.ae_derivativeOrbitBounds hχ, htrack, hgrid] with w hd ht hg
  exact ⟨ht, orbitNeighborhoods_of_block_bounds (orbitBlockBounds_of_derivative hd), hg⟩

end CriticalAMO
