module

public import AA_EmpiricalInvariant
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Extracting an empirical weak limit by Prokhorov's theorem

The base path is deterministic. Its marginal laws are tight if they
converge on a complete separable metric base. Compact preimages then
give tightness of the joint empirical laws, as for a compact fiber.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {X Ω B : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {σ : Measure X} [IsProbabilityMeasure σ] {p : ℕ → X → Ω}

/-- The law of the first N+1 observations, to avoid an exceptional
zero-length denominator. Its use below always requires a.e. measurability. -/
def empiricalLaw (σ : Measure X) [IsProbabilityMeasure σ] (p : ℕ → X → Ω)
    (N : ℕ) : ProbabilityMeasure Ω :=
  ⟨(↑(N+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N+1), σ.map (p i), by
    constructor
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      (ENNReal.natCast_ne_top _)⟩

theorem integral_empiricalLaw (hp : ∀ i, AEMeasurable (p i) σ) (N : ℕ)
    (F : Ω → ℝ) (hF : Measurable F) (hb : ∃ C : ℝ, ∀ z, |F z| ≤ C) :
    (∫ z, F z ∂(empiricalLaw σ p N : Measure Ω)) =
      (∑ i ∈ Finset.range (N+1), ∫ x, F (p i x) ∂σ) / (↑(N+1) : ℝ) := by
  obtain ⟨C, hC⟩ := hb
  have hi (i : ℕ) : Integrable F (σ.map (p i)) :=
    .of_bound hF.aestronglyMeasurable C (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
  change (∫ z, F z ∂((↑(N+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N+1), σ.map (p i))) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun i _ => hi i), smul_eq_mul, mul_comm, div_eq_mul_inv]
  exact congrArg (fun z : ℝ => z * (↑(N+1) : ℝ)⁻¹)
    (Finset.sum_congr rfl fun i _ => integral_map (hp i) hF.aestronglyMeasurable)

variable [MetricSpace Ω] [BorelSpace Ω]

/-- Testing weak convergence of the averaged probability laws agrees
with the scalar form used for entropy and envelope estimates. -/
theorem tendsto_empiricalLaw_iff (hp : ∀ i, AEMeasurable (p i) σ)
    {n : ℕ → ℕ} {μ : ProbabilityMeasure Ω} :
    Tendsto (empiricalLaw σ p ∘ n) atTop (𝓝 μ) ↔
      EmpiricalLimit σ p (fun j => n j + 1) μ := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro ht F hF hb
    obtain ⟨C, hC⟩ := hb
    let f : BoundedContinuousFunction Ω ℝ := .mkOfBound ⟨F, hF⟩ (C + C)
      (fun x y => (dist_le_norm_add_norm (F x) (F y)).trans (add_le_add
        (by simpa only [Real.norm_eq_abs] using hC x) (by simpa only [Real.norm_eq_abs] using hC y)))
    exact (ht f).congr' (Eventually.of_forall fun j =>
      integral_empiricalLaw hp (n j) F hF.measurable ⟨C, hC⟩)
  · intro h F
    have hb : ∃ C : ℝ, ∀ z, |F z| ≤ C :=
      ⟨‖F‖, fun z => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z⟩
    exact (h F F.continuous hb).congr' (Eventually.of_forall fun j =>
      (integral_empiricalLaw hp (n j) F F.continuous.measurable hb).symm)

variable [SecondCountableTopology Ω]

/-- Tightness of the empirical laws gives a single subsequence for all
bounded continuous tests. The observations need not be stationary. -/
theorem exists_empiricalLimit_of_tight (hp : ∀ i, AEMeasurable (p i) σ)
    (ht : IsTightMeasureSet (range (fun N => (empiricalLaw σ p N : Measure Ω)))) :
    ∃ (μ : Measure Ω) (n : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono n ∧
      EmpiricalLimit σ p n μ := by
  have hc : IsCompact (closure (range (empiricalLaw σ p))) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert ht using 1
    ext m
    simp only [mem_ofPred_eq, mem_range, exists_exists_eq_and]
  obtain ⟨μ, _, n, hn, hl⟩ := hc.tendsto_subseq
    (x := empiricalLaw σ p) (fun j => subset_closure (mem_range_self j))
  exact ⟨μ, fun j => n j + 1, inferInstance, fun _ _ hij => Nat.succ_lt_succ (hn hij),
    (tendsto_empiricalLaw_iff hp).mp hl⟩

variable [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology B] [CompleteSpace B] {π : Ω → B}

omit [SecondCountableTopology Ω] [BorelSpace Ω] in
/-- The inverse image of a compact base set controls the mass of the
whole empirical law; no tightness of a conditional law is required. -/
theorem tight_of_tendsto_map (m : ℕ → ProbabilityMeasure Ω) (hπ : Measurable π)
    (hproper : ∀ K : Set B, IsCompact K → IsCompact (π ⁻¹' K))
    {ν : ProbabilityMeasure B} (ht : Tendsto (fun N => (m N).map π) atTop (𝓝 ν)) :
    IsTightMeasureSet (range (fun N => (m N : Measure Ω))) := by
  have hc := ht.isCompact_insert_range.closure_of_subset (subset_insert ν _)
  have htight := isTightMeasureSet_of_isCompact_closure hc
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight ⊢
  intro ε hε
  obtain ⟨K, hK, h⟩ := htight ε hε
  refine ⟨π ⁻¹' K, hproper K hK, ?_⟩
  rintro _ ⟨N, rfl⟩
  rw [← preimage_compl, ← Measure.map_apply hπ hK.isClosed.measurableSet.compl]
  exact h _ ⟨(m N).map π, ⟨N, rfl⟩, rfl⟩

omit [SecondCountableTopology Ω] [BorelSpace Ω] [MetricSpace Ω]
  [SecondCountableTopology B] [CompleteSpace B] in
theorem tendsto_empiricalLaw_map_of_base_averages
    (hp : ∀ i, AEMeasurable (p i) σ) (hπ : Measurable π)
    (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (p i x) = b i)
    {ν : Measure B} [IsProbabilityMeasure ν]
    (hfreq : ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν))) :
    Tendsto (fun N => (empiricalLaw σ p N).map π) atTop (𝓝 ν.toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro F
  have hF (z) : |F z| ≤ ‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z
  refine ((hfreq F F.continuous ⟨‖F‖, hF⟩).comp (tendsto_add_atTop_nat 1)).congr'
    (Eventually.of_forall fun N => ?_)
  dsimp only [Function.comp_apply]
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hπ.aemeasurable F.continuous.aestronglyMeasurable,
    integral_empiricalLaw hp N (fun z => F (π z)) (F.continuous.measurable.comp hπ)
      ⟨‖F‖, fun z => hF _⟩]
  refine congrArg (fun z : ℝ => z / (↑(N+1) : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
  rw [← show (∫ _ : X, F (b i) ∂σ) = F (b i) by simp]
  exact integral_congr_ae ((hb i).mono fun _ hx => congrArg F hx.symm)

/-- Prokhorov extraction from a deterministic base trajectory whose
empirical distribution converges on the complete, separable base. -/
theorem exists_empiricalLimit_of_base_averages
    (hp : ∀ i, AEMeasurable (p i) σ) (hπ : Measurable π)
    (hproper : ∀ K : Set B, IsCompact K → IsCompact (π ⁻¹' K))
    (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (p i x) = b i)
    {ν : Measure B} [IsProbabilityMeasure ν]
    (hfreq : ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν))) :
    ∃ (μ : Measure Ω) (n : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono n ∧
      EmpiricalLimit σ p n μ :=
  exists_empiricalLimit_of_tight hp (tight_of_tendsto_map (empiricalLaw σ p) hπ hproper
    (tendsto_empiricalLaw_map_of_base_averages hp hπ b hb hfreq))

omit [MetricSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  [MetricSpace B] [BorelSpace B] [SecondCountableTopology B] [CompleteSpace B] in
theorem empiricalLaw_map (hp : ∀ i, AEMeasurable (p i) σ) (hπ : Measurable π) (N : ℕ) :
    (empiricalLaw σ p N).map π = empiricalLaw σ (fun i => π ∘ p i) N := by
  apply ProbabilityMeasure.toMeasure_injective
  ext S hS
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hπ hS]
  change ((↑(N+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N+1), σ.map (p i)) (π ⁻¹' S) =
    ((↑(N+1) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N+1), σ.map (π ∘ p i)) S
  rw [smul_apply, smul_apply, sum_apply, sum_apply]
  refine congrArg (fun z : ℝ≥0∞ => (↑(N+1) : ℝ≥0∞)⁻¹ • z) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Measure.map_apply_of_aemeasurable (hp i) (hπ hS),
    Measure.map_apply_of_aemeasurable (hπ.comp_aemeasurable (hp i)) hS]
  rfl

omit [SecondCountableTopology Ω] in
/-- Relative closed sets are pullbacks of ambient closed sets. Thus
ambient convergence to a law on S is enough for convergence on S,
even when S is not closed. This avoids extending continuous tests. -/
theorem EmpiricalLimit.of_subtype {S : Set Ω} {q : ℕ → X → S} {n : ℕ → ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (h : EmpiricalLimit σ (fun i => Subtype.val ∘ q i) n μ)
    (hq : ∀ i, AEMeasurable (q i) σ) (hn : Tendsto n atTop atTop)
    (hS : MeasurableSet S) (hμ : ∀ᵐ z ∂μ, z ∈ S) :
    IsProbabilityMeasure (μ.comap (Subtype.val : S → Ω)) ∧
      EmpiricalLimit σ q n (μ.comap (Subtype.val : S → Ω)) := by
  let v : S → Ω := Subtype.val
  have hv : Measurable v := measurable_subtypeVal
  have he : (μ.comap v).map v = μ := by
    rw [(MeasurableEmbedding.subtypeVal hS).map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem hμ]
  have hprob : IsProbabilityMeasure (μ.comap v) :=
    (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).mp (by rw [he]; infer_instance)
  let m (j : ℕ) := n j - 1
  have hm : ∀ᶠ j in atTop, m j + 1 = n j :=
    (hn.eventually (eventually_ge_atTop 1)).mono fun _ hj => Nat.sub_add_cancel hj
  have hl : EmpiricalLimit σ (fun i => v ∘ q i) (fun j => m j + 1) μ := by
    intro F hF hb
    refine (h F hF hb).congr' ?_
    filter_upwards [hm] with j hj
    rw [hj]
  let ν : ProbabilityMeasure S := (μ.comap v).toProbabilityMeasure
  have ht : Tendsto (fun j => (empiricalLaw σ q (m j)).map v) atTop (𝓝 (ν.map v)) := by
    simp_rw [empiricalLaw_map hq hv]
    exact (tendsto_empiricalLaw_iff (fun i => hv.comp_aemeasurable (hq i))).mpr
      (show EmpiricalLimit σ (fun i => v ∘ q i) (fun j => m j + 1) ((μ.comap v).map v) by
        rw [he]
        exact hl)
  have ht' : Tendsto (empiricalLaw σ q ∘ m) atTop (𝓝 ν) := by
    refine tendsto_of_forall_isClosed_limsup_le' fun F hF => ?_
    obtain ⟨A, hA, rfl⟩ := isClosed_induced_iff.mp hF
    have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht hA
    simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hv hA.measurableSet,
      Function.comp_apply] using hlim
  refine ⟨hprob, fun F hF hb => ?_⟩
  refine ((tendsto_empiricalLaw_iff hq).mp ht' F hF hb).congr' ?_
  filter_upwards [hm] with j hj
  rw [hj]

/-- Extract in the large space, identify the base, then restrict the
same subsequence to the full-measure state space. The ambient space
may include points where the intended dynamics is undefined. -/
theorem exists_empiricalLimit_on_subtype {S : Set Ω} (hS : MeasurableSet S) (q : ℕ → X → S)
    (hq : ∀ i, AEMeasurable (q i) σ) (hπ : Continuous π)
    (hproper : ∀ K : Set B, IsCompact K → IsCompact (π ⁻¹' K))
    (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (q i x) = b i)
    {ν : Measure B} [IsProbabilityMeasure ν]
    (hfreq : ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν)))
    {A : Set B} (hA : ∀ᵐ z ∂ν, z ∈ A) (hsub : π ⁻¹' A ⊆ S) :
    ∃ (μ : Measure S) (n : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono n ∧
      EmpiricalLimit σ q n μ ∧ μ.map (π ∘ Subtype.val) = ν := by
  let v : S → Ω := Subtype.val
  have hv : Measurable v := measurable_subtypeVal
  have hp (i : ℕ) : AEMeasurable (v ∘ q i) σ := hv.comp_aemeasurable (hq i)
  obtain ⟨ρ, n, hρ, hn, he⟩ :=
    exists_empiricalLimit_of_base_averages hp hπ.measurable hproper b hb hfreq
  have hmap := he.map_eq_of_base_averages hp hπ.measurable
    (ae_of_all _ fun _ => hπ.continuousAt) b hb hfreq hn.tendsto_atTop
  have hm : ∀ᵐ z ∂ρ, z ∈ S := by
    rw [← hmap] at hA
    exact (ae_of_ae_map hπ.measurable.aemeasurable hA).mono fun _ hx => hsub hx
  obtain ⟨hμ, hq'⟩ := he.of_subtype hq hn.tendsto_atTop hS hm
  refine ⟨ρ.comap v, n, hμ, hn, hq', ?_⟩
  rw [← Measure.map_map hπ.measurable hv, (MeasurableEmbedding.subtypeVal hS).map_comap,
    Subtype.range_coe, Measure.restrict_eq_self_of_ae_mem hm, hmap]

/-- The empirical compactness step in (E4), with the dynamics and
the closed graph specified only in the full-measure subspace. -/
theorem exists_invariant_empiricalLimit_on_subtype {S : Set Ω} (hS : MeasurableSet S) (q : ℕ → X → S)
    (hq : ∀ i, AEMeasurable (q i) σ) (hπ : Continuous π)
    (hproper : ∀ K : Set B, IsCompact K → IsCompact (π ⁻¹' K))
    (b : ℕ → B) (hb : ∀ i, ∀ᵐ x ∂σ, π (q i x) = b i)
    {ν : Measure B} [IsProbabilityMeasure ν]
    (hfreq : ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
      Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν)))
    {A : Set B} (hA : ∀ᵐ z ∂ν, z ∈ A) (hsub : π ⁻¹' A ⊆ S)
    {T : S → S} (hT : Continuous T)
    (hstep : ∀ i, ∀ᵐ x ∂σ, q (i+1) x = T (q i x))
    {G : Set S} (hG : IsClosed G) (hgraph : ∀ i, ∀ᵐ x ∂σ, q i x ∈ G) :
    ∃ (μ : Measure S) (n : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono n ∧
      EmpiricalLimit σ q n μ ∧ μ.map (π ∘ Subtype.val) = ν ∧
      MeasurePreserving T μ μ ∧ ∀ᵐ z ∂μ, z ∈ G := by
  obtain ⟨μ, n, hμ, hn, he, hmap⟩ :=
    exists_empiricalLimit_on_subtype hS q hq hπ hproper b hb hfreq hA hsub
  exact ⟨μ, n, hμ, hn, he, hmap,
    he.measurePreserving hq hn.tendsto_atTop hT.measurable
      (ae_of_all _ fun _ => hT.continuousAt) hstep,
    he.ae_mem_closed hG hgraph⟩

end CriticalAMO
