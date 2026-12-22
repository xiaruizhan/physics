module

public import AA_EmpiricalCells
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Identification of the empirical limit

Continuity cells for both the pushforward and its proposed limit are
obtained by thickening closed sets. This allows maps that are only
continuous almost everywhere and does not assume invariance in advance.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set Metric
open scoped Topology

variable {X Ω B : Type*} [MeasurableSpace X] [PseudoMetricSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [PseudoMetricSpace B] [MeasurableSpace B] [BorelSpace B]
  {σ : Measure X} {μ : Measure Ω} {ν : Measure B}
  {p : ℕ → X → Ω} {n : ℕ → ℕ} {π : Ω → B}

/-- It suffices to compare the measures on their common continuity sets.
Thicken a closed set at radii avoiding both exceptional sets. -/
theorem measure_ext_of_common_continuity_cells {ρ : Measure B}
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (h : ∀ S : Set B, MeasurableSet S → ρ (frontier S) = 0 → ν (frontier S) = 0 → ρ S = ν S) :
    ρ = ν := by
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := B), borel_eq_generateFrom_isClosed]
  obtain ⟨r, hr, hr'⟩ := exists_null_frontiers_thickening (ρ + ν) F
  have hr0 : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hr, Eventually.of_forall fun i => (hr' i).1⟩
  have ht (m : Measure B) [IsFiniteMeasure m] :=
    (tendsto_measure_thickening_of_isClosed (μ := m) (s := F)
      ⟨1, zero_lt_one, measure_ne_top _ _⟩ hF).comp hr0
  refine tendsto_nhds_unique ((ht ρ).congr' (Eventually.of_forall fun i => ?_)) (ht ν)
  have hbd := (hr' i).2
  rw [add_apply, add_eq_zero] at hbd
  exact h _ isOpen_thickening.measurableSet hbd.1 hbd.2

omit [OpensMeasurableSpace Ω] [MeasurableSpace B] [BorelSpace B] in
theorem frontier_preimage_null_of_ae_continuous {S : Set B}
    (hcont : ∀ᵐ z ∂μ, ContinuousAt π z) (hpre : μ (π ⁻¹' frontier S) = 0) :
    μ (frontier (π ⁻¹' S)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem] at hpre ⊢
  filter_upwards [hcont, hpre] with x hxc hx
  change π x ∈ (frontier S)ᶜ at hx
  change x ∈ (frontier (π ⁻¹' S))ᶜ
  rw [compl_frontier_eq_union_interior] at hx ⊢
  simp only [mem_union, mem_interior_iff_mem_nhds] at hx ⊢
  rw [← preimage_compl]
  exact hx.imp (fun h => hxc.preimage_mem_nhds h) (fun h => hxc.preimage_mem_nhds h)

/-- Identify the pushforward of an empirical limit under an almost
everywhere continuous map by the limit of the projected observations. -/
theorem EmpiricalLimit.map_eq_of_ae_continuous
    [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : EmpiricalLimit σ p n μ) (hp : ∀ i, AEMeasurable (p i) σ)
    (hπ : Measurable π) (hcont : ∀ᵐ z ∂μ, ContinuousAt π z)
    (h' : EmpiricalLimit σ (fun i => π ∘ p i) n ν) : μ.map π = ν := by
  have : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  apply measure_ext_of_common_continuity_cells
  intro S hS hρ hν
  rw [Measure.map_apply hπ isClosed_frontier.measurableSet] at hρ
  rw [Measure.map_apply hπ hS]
  have hbd := frontier_preimage_null_of_ae_continuous hcont hρ
  have ht := h.tendsto_indicator hp (hπ hS) hbd
  have ht' := h'.tendsto_indicator (fun i => hπ.comp_aemeasurable (hp i)) hS hν
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  refine tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun j => ?_)) ht'
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  exact indicator_comp_right π (s := S) (g := (1 : B → ℝ))

omit [OpensMeasurableSpace Ω] in
theorem EmpiricalLimit.congr_ae (h : EmpiricalLimit σ p n μ) {q : ℕ → X → Ω}
    (hq : ∀ i, ∀ᵐ x ∂σ, p i x = q i x) : EmpiricalLimit σ q n μ := by
  intro F hF hb
  refine (h F hF hb).congr' (Eventually.of_forall fun j => ?_)
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  exact integral_congr_ae ((hq i).mono fun _ hx => congrArg F hx)

omit [OpensMeasurableSpace Ω] in
/-- Deleting the initial observation changes each bounded continuous
average by at most twice its uniform bound divided by the length. -/
theorem EmpiricalLimit.shift [IsProbabilityMeasure σ] (h : EmpiricalLimit σ p n μ)
    (hn : Tendsto n atTop atTop) : EmpiricalLimit σ (fun i => p (i+1)) n μ := by
  intro F hF hb
  obtain ⟨C, hC⟩ := hb
  let g (i : ℕ) := ∫ x, F (p i x) ∂σ
  have hg (i : ℕ) : ‖g i‖ ≤ C := by
    have hnorm : ∀ᵐ x ∂σ, ‖F (p i x)‖ ≤ C :=
      ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC _
    simpa [g] using norm_integral_le_of_norm_le_const hnorm
  have h₀ : Tendsto (fun j => (g (n j) - g 0) / n j) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun j => ?_) ((tendsto_const_div_atTop_nhds_zero_nat (C + C)).comp hn)
    rw [norm_div, Real.norm_natCast]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hg _) (hg _)))
      (Nat.cast_nonneg _)
  have ht := (h F hF ⟨C, hC⟩).add h₀
  rw [add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  change (∑ i ∈ Finset.range (n j), g i) / n j + (g (n j) - g 0) / n j =
    (∑ i ∈ Finset.range (n j), g (i+1)) / n j
  rw [← Finset.sum_range_sub, Finset.sum_sub_distrib, ← add_div, add_sub_cancel]

omit [OpensMeasurableSpace Ω] in
/-- Invariance follows from the orbit relation, including when the
ambient dynamical map is only continuous almost everywhere. -/
theorem EmpiricalLimit.measurePreserving [BorelSpace Ω] [IsProbabilityMeasure σ]
    [IsProbabilityMeasure μ] (h : EmpiricalLimit σ p n μ)
    (hp : ∀ i, AEMeasurable (p i) σ) (hn : Tendsto n atTop atTop)
    {T : Ω → Ω} (hT : Measurable T) (hcont : ∀ᵐ z ∂μ, ContinuousAt T z)
    (hstep : ∀ i, ∀ᵐ x ∂σ, p (i+1) x = T (p i x)) : MeasurePreserving T μ μ :=
  ⟨hT, h.map_eq_of_ae_continuous hp hT hcont ((h.shift hn).congr_ae hstep)⟩

/-- Closed constraints are retained by the limit. In particular this
applies to a spectrum graph closed in the chosen state space. -/
theorem EmpiricalLimit.ae_mem_closed [IsProbabilityMeasure μ]
    (h : EmpiricalLimit σ p n μ) {S : Set Ω} (hS : IsClosed S)
    (hsupp : ∀ i, ∀ᵐ x ∂σ, p i x ∈ S) : ∀ᵐ z ∂μ, z ∈ S := by
  have hlim := tendsto_integral_thickenedIndicator_of_isClosed μ
    hS (δs := fun n => (1 : ℝ) / (n + 1))
    (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  apply (mem_ae_iff_prob_eq_one hS.measurableSet).mpr
  apply (ENNReal.toReal_eq_one_iff _).mp
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_))
  have hδ : 0 < (1 : ℝ) / (k + 1) := Nat.one_div_pos_of_nat
  let u := thickenedIndicator hδ S
  have h1 := h (fun _ => (1 : ℝ)) continuous_const ⟨1, fun _ => by simp⟩
  rw [show (∫ _ : Ω, (1 : ℝ) ∂μ) = 1 by simp] at h1
  have hu := h (fun z => (u z : ℝ)) (NNReal.continuous_coe.comp u.continuous)
    ⟨1, fun z => by
      exact (abs_of_nonneg (u z).val_nonneg).le.trans
        (NNReal.coe_le_coe.mpr (thickenedIndicator_le_one hδ S z))⟩
  refine tendsto_nhds_unique (h1.congr' (Eventually.of_forall fun j => ?_)) hu
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  refine integral_congr_ae ?_
  filter_upwards [hsupp i] with x hx
  simp only [u, thickenedIndicator_one hδ S hx, NNReal.coe_one]

/-- A deterministic base path with the prescribed weak averages
identifies the projected law of every empirical subsequential limit. -/
theorem EmpiricalLimit.map_eq_of_base_averages
    [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : EmpiricalLimit σ p n μ) (hp : ∀ i, AEMeasurable (p i) σ)
    (hπ : Measurable π) (hcont : ∀ᵐ z ∂μ, ContinuousAt π z)
    (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (p i x) = b i)
    (hfreq : ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν)))
    (hn : Tendsto n atTop atTop) : μ.map π = ν := by
  apply h.map_eq_of_ae_continuous hp hπ hcont
  intro F hF hbound
  refine ((hfreq F hF hbound).comp hn).congr' (Eventually.of_forall fun j => ?_)
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← show (∫ _ : X, F (b i) ∂σ) = F (b i) by simp]
  exact integral_congr_ae ((hb i).mono fun _ hx => congrArg F hx.symm)

omit [PseudoMetricSpace B] [BorelSpace B] in
/-- Cylinder-frequency version of the base identification. Only
the pullbacks of the generating cells need null boundaries. No
topology is required on the base itself. -/
theorem EmpiricalLimit.map_eq_of_generating_frequencies
    [IsProbabilityMeasure σ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : EmpiricalLimit σ p n μ) (hp : ∀ i, AEMeasurable (p i) σ)
    (hπ : Measurable π) (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (p i x) = b i)
    {C : Set (Set B)} (hgen : ‹MeasurableSpace B› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hbd : ∀ S ∈ C, μ (frontier (π ⁻¹' S)) = 0)
    (hfreq : ∀ S ∈ C, Tendsto
      (fun N => (∑ i ∈ Finset.range N, S.indicator (1 : B → ℝ) (b i)) / N) atTop (𝓝 (ν.real S)))
    (hn : Tendsto n atTop atTop) : μ.map π = ν := by
  have : IsProbabilityMeasure (μ.map π) :=
    (Measure.isProbabilityMeasure_map_iff hπ.aemeasurable).mpr inferInstance
  refine ext_of_generate_finite C hgen hpi (fun S hS => ?_) (by simp)
  have hm : MeasurableSet S := by
    rw [hgen]
    exact MeasurableSpace.measurableSet_generateFrom hS
  rw [Measure.map_apply hπ hm]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have ht := h.tendsto_indicator hp (hπ hm) (hbd S hS)
  refine tendsto_nhds_unique (ht.congr' (Eventually.of_forall fun j => ?_)) ((hfreq S hS).comp hn)
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← show (∫ _ : X, S.indicator (1 : B → ℝ) (b i) ∂σ) =
    S.indicator (1 : B → ℝ) (b i) by simp]
  refine integral_congr_ae ?_
  filter_upwards [hb i] with x hx
  exact (indicator_comp_right π (s := S) (g := (1 : B → ℝ))).trans
    (congrArg (S.indicator (1 : B → ℝ)) hx)

end CriticalAMO
