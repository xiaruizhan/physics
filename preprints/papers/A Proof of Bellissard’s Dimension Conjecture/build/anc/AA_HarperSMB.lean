module

public import AA_HarperChain

/-! # An integrable envelope for finite-grid information

The maximal information estimate uses the first time that the
conditional probability drops below a threshold. The resulting
integrable envelope can be used in the triangular ergodic theorem.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {S : Set Ω}
  {J : ℕ} {Q : Ω → Fin J} {T : Ω → Ω}

/-- Stop at the first index where the conditional probability of S
is below t. Each stopping event is measurable at that very index. -/
theorem measure_atomProb_ever_lt [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (hS : MeasurableSet S) (t : ℝ) :
    (μ.restrict S) (⋃ n, {x | atomProb μ (ℱ n) S x < t}) ≤ ENNReal.ofReal t := by
  let E (n : ℕ) := {x | atomProb μ (ℱ n) S x < t}
  have hE (n : ℕ) : MeasurableSet[ℱ n] (E n) :=
    measurableSet_lt measurable_atomProb measurable_const
  have hD (n : ℕ) : MeasurableSet[ℱ n] (disjointed E n) := by
    rw [disjointed_eq_inter_compl]
    exact (hE n).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun (hj : j < n) => (ℱ.mono hj.le _ (hE j)).compl)
  have hd (n : ℕ) : MeasurableSet (disjointed E n) := ℱ.le n _ (hD n)
  have hs (n : ℕ) : (μ.restrict S) (disjointed E n) ≤
      ENNReal.ofReal t * μ (disjointed E n) := by
    rw [← trim_measurableSet_eq (ℱ.le n) (hD n), trim_restrict_eq_trim_atomProb (ℱ.le n) hS,
      trim_measurableSet_eq (ℱ.le n) (hD n), withDensity_apply _ (hd n), ← setLIntegral_const]
    refine setLIntegral_mono' (hd n) fun x hx => ENNReal.ofReal_le_ofReal ?_
    exact (show atomProb μ (ℱ n) S x < t from disjointed_subset E n hx).le
  change (μ.restrict S) (⋃ n, E n) ≤ _
  rw [← iUnion_disjointed, measure_iUnion (disjoint_disjointed _) hd]
  refine (tsum_le_tsum hs).trans ?_
  rw [ENNReal.tsum_mul_left, ← measure_iUnion (disjoint_disjointed _) hd]
  calc
    _ ≤ ENNReal.ofReal t * μ univ := mul_le_mul_right (measure_mono (subset_univ _)) _
    _ = _ := by rw [measure_univ, mul_one]

/-- Count exceedances of integer thresholds, using the upper tail to
integrate the count. This avoids assuming the supremum is finite. -/
theorem integrable_count_of_summable_measures {E : ℕ → Set Ω}
    (hE : ∀ n, MeasurableSet (E n)) (hfin : (∑' n, μ (E n)) ≠ ∞) :
    ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ᵐ x ∂μ, ∀ r : ℝ, (∀ k : ℕ, (k : ℝ) < r → x ∈ E k) → r ≤ B x := by
  let f (k : ℕ) := (E k).indicator (1 : Ω → ℝ≥0∞)
  let g (x : Ω) := ∑' k, f k x
  have hm (k : ℕ) : Measurable (f k) := measurable_one.indicator (hE k)
  have hg : Measurable g := Measurable.tsum hm
  have hi : (∫⁻ x, g x ∂μ) ≠ ∞ := by
    unfold g
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    simp_rw [f, lintegral_indicator_one (hE _)]
    exact hfin
  refine ⟨fun x => (g x).toReal, integrable_toReal_of_lintegral_ne_top hg.aemeasurable hi, ?_⟩
  filter_upwards [ae_lt_top hg hi] with x hx r hr
  have he : (∑ k ∈ Finset.range ⌈r⌉₊, f k x) = (⌈r⌉₊ : ℝ≥0∞) := by
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞)) (fun k hk =>
      show f k x = 1 from indicator_of_mem (hr k (Nat.lt_ceil.mp (Finset.mem_range.mp hk))) _)]
    simp
  have hle : (⌈r⌉₊ : ℝ≥0∞) ≤ g x := he ▸ sum_le_tsum _
  exact (Nat.le_ceil r).trans (by simpa using ENNReal.toReal_mono hx.ne hle)

/-- An observed atom crosses the probability threshold exp(−t) at
some conditioning length. -/
def informationHit (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (Q : Ω → Fin J) (t : ℝ) : Set Ω :=
  ⋃ a : Fin J, (⋃ n, {x | atomProb μ (ℱ n) {y | Q y = a} x < Real.exp (-t)}) ∩ {x | Q x = a}

theorem measurableSet_informationHit (ℱ : Filtration ℕ mΩ)
    (hQ : ∀ a, MeasurableSet {x | Q x = a}) (t : ℝ) :
    MeasurableSet (informationHit μ ℱ Q t) :=
  MeasurableSet.iUnion fun a => (MeasurableSet.iUnion fun n =>
    ℱ.le n _ (measurableSet_lt measurable_atomProb measurable_const)).inter (hQ a)

/-- The exponential tail estimate for the maximal information. -/
theorem measure_informationHit_le [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    (hQ : ∀ a, MeasurableSet {x | Q x = a}) (t : ℝ) :
    μ (informationHit μ ℱ Q t) ≤ J * ENNReal.ofReal (Real.exp (-t)) := by
  unfold informationHit
  refine (measure_iUnion_fintype_le μ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin J, ENNReal.ofReal (Real.exp (-t)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have hm : MeasurableSet (⋃ n, {x | atomProb μ (ℱ n) {y | Q y = a} x < Real.exp (-t)}) :=
        MeasurableSet.iUnion fun n => ℱ.le n _ (measurableSet_lt measurable_atomProb measurable_const)
      rw [← Measure.restrict_apply hm]
      exact measure_atomProb_ever_lt ℱ (hQ a) _
    _ = _ := by simp [nsmul_eq_mul]

/-- The information variables of a finite measurable partition along
an increasing filtration share an integrable envelope. -/
theorem exists_integrable_conditionalInfo_bound [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∃ B : Ω → ℝ, Integrable B μ ∧
      ∀ᵐ x ∂μ, ∀ j, 0 ≤ conditionalInfo μ (ℱ j) Q x ∧ conditionalInfo μ (ℱ j) Q x ≤ B x := by
  let E (k : ℕ) := informationHit μ ℱ Q k
  have hm (k : ℕ) : MeasurableSet (E k) := measurableSet_informationHit ℱ hQ _
  have hfin : (∑' k, μ (E k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun k : ℕ =>
      measure_informationHit_le (μ := μ) ℱ hQ k))
    rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _)
      Real.summable_exp_neg_nat]
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top
  obtain ⟨B, hi, hB⟩ := integrable_count_of_summable_measures hm hfin
  refine ⟨B, hi, ?_⟩
  filter_upwards [hB, ae_all_iff.mpr (fun n => ae_exp_neg_conditionalInfo (μ := μ) (ℱ.le n) hQ),
    ae_all_iff.mpr (fun n => ae_conditionalInfo_nonneg (μ := μ) (ℱ.le n) hQ)] with x hx he hn j
  refine ⟨hn j, hx _ fun k hk => mem_iUnion.mpr ⟨Q x, mem_iUnion.mpr ⟨j, ?_⟩, rfl⟩⟩
  change observedAtomProb μ (ℱ j) Q x < Real.exp (-(k : ℝ))
  rw [← he j]
  exact Real.exp_lt_exp.mpr (neg_lt_neg hk)

end CriticalAMO
