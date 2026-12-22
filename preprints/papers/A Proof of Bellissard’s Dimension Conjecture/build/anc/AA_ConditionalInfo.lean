module

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith

/-! # Information of the observed atom of a finite partition -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal Topology

variable {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {S : Set Ω}

/-- Conditional probability of a set, as a real-valued function. -/
def atomProb (μ : Measure Ω) (m : MeasurableSpace Ω) (S : Set Ω) : Ω → ℝ :=
  μ[S.indicator (1 : Ω → ℝ) | m]

theorem measurable_atomProb : Measurable[m] (atomProb μ m S) :=
  stronglyMeasurable_condExp.measurable

theorem atomProb_nonneg : 0 ≤ᵐ[μ] atomProb μ m S := by
  refine condExp_nonneg ?_
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx]

theorem atomProb_le_one [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hS : MeasurableSet S) :
    atomProb μ m S ≤ᵐ[μ] fun _ => 1 := by
  have hle : S.indicator (1 : Ω → ℝ) ≤ᵐ[μ] fun _ => 1 := by
    filter_upwards with x
    by_cases hx : x ∈ S <;> simp [hx]
  have h := condExp_mono (m := m) ((integrable_const (1 : ℝ)).indicator hS)
    (integrable_const (1 : ℝ)) hle
  rwa [condExp_const hm] at h

/-- On the conditioning sigma-algebra, restriction to the atom is
exactly the measure with density given by its conditional probability. -/
theorem trim_restrict_eq_trim_atomProb [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hS : MeasurableSet S) :
    (μ.restrict S).trim hm = (μ.withDensity (fun x => ENNReal.ofReal (atomProb μ m S x))).trim hm := by
  refine @Measure.ext Ω m _ _ fun t ht => ?_
  have hint : Integrable (atomProb μ m S) μ := integrable_condExp
  have hsi : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hS
  rw [trim_measurableSet_eq hm ht, trim_measurableSet_eq hm ht,
    Measure.restrict_apply (hm _ ht), withDensity_apply _ (hm _ ht),
    ← ofReal_integral_eq_lintegral_ofReal hint.restrict (ae_restrict_of_ae atomProb_nonneg),
    atomProb, setIntegral_condExp hm hsi ht,
    integral_indicator_one hS, measureReal_restrict_apply hS, inter_comm S t, Measure.real_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- A point almost surely belongs to an atom of strictly positive
conditional probability. This also holds at the limiting filtration. -/
theorem ae_mem_atomProb_pos_le_one
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, x ∈ S → 0 < atomProb μ m S x ∧ atomProb μ m S x ≤ 1 := by
  let E := {x | atomProb μ m S x = 0}
  have hE : MeasurableSet[m] E := measurableSet_eq_fun measurable_atomProb measurable_const
  have hz : μ (E ∩ S) = 0 := by
    rw [← Measure.restrict_apply (hm _ hE), ← trim_measurableSet_eq hm hE,
      trim_restrict_eq_trim_atomProb hm hS, trim_measurableSet_eq hm hE,
      withDensity_apply _ (hm _ hE)]
    have he : (fun x => ENNReal.ofReal (atomProb μ m S x)) =ᵐ[μ.restrict E] 0 := by
      filter_upwards [ae_restrict_mem (hm _ hE)] with x hx
      change atomProb μ m S x = 0 at hx
      simp [hx]
    rw [lintegral_congr_ae he]
    exact lintegral_zero
  have hne : ∀ᵐ x ∂μ, x ∉ E ∩ S := by simpa [ae_iff] using hz
  filter_upwards [hne, atomProb_nonneg (m := m) (S := S), atomProb_le_one hm hS]
    with x hx hn hu hxs
  exact ⟨lt_of_le_of_ne hn (fun he => hx ⟨he.symm, hxs⟩), hu⟩

/-- A single atom contributes an integrable amount of information,
because the density-weighted logarithm is bounded by one. -/
theorem integrable_atomInfo
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hS : MeasurableSet S) :
    Integrable (S.indicator (fun x => -Real.log (atomProb μ m S x))) μ := by
  have hpm : Measurable[m] (atomProb μ m S) := measurable_atomProb
  have hp : Measurable (atomProb μ m S) := hpm.mono hm le_rfl
  apply (integrable_indicator_iff hS).mpr
  apply integrable_of_integrable_trim hm
  rw [trim_restrict_eq_trim_atomProb hm hS]
  refine Integrable.trim hm ?_ hpm.log.neg.stronglyMeasurable
  rw [integrable_withDensity_iff_integrable_smul' hp.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_const (1 : ℝ)).mono'
    ((hp.ennreal_ofReal.ennreal_toReal.smul hp.log.neg).aestronglyMeasurable) ?_
  filter_upwards [atomProb_nonneg (m := m) (S := S), atomProb_le_one hm hS] with x hn hu
  change 0 ≤ atomProb μ m S x at hn
  change atomProb μ m S x ≤ 1 at hu
  rw [ENNReal.toReal_ofReal hn, smul_eq_mul, mul_neg,
    show -(atomProb μ m S x * Real.log (atomProb μ m S x)) =
      Real.negMulLog (atomProb μ m S x) from by rw [Real.negMulLog_eq_neg],
    Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hn hu)]
  exact (Real.negMulLog_le_one_sub_self hn).trans (sub_le_self _ hn)

variable {J : ℕ} {Q : Ω → Fin J}

/-- The conditional probability of the atom actually observed. -/
def observedAtomProb (μ : Measure Ω) (m : MeasurableSpace Ω) (Q : Ω → Fin J) (x : Ω) : ℝ :=
  atomProb (mΩ := mΩ) μ m {y | Q y = Q x} x

/-- The information of the current symbol given a sigma-algebra. -/
def conditionalInfo (μ : Measure Ω) (m : MeasurableSpace Ω) (Q : Ω → Fin J) (x : Ω) : ℝ :=
  -Real.log (observedAtomProb (mΩ := mΩ) μ m Q x)

theorem ae_observedAtomProb_pos_le_one [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∀ᵐ x ∂μ, 0 < observedAtomProb μ m Q x ∧ observedAtomProb μ m Q x ≤ 1 := by
  filter_upwards [ae_all_iff.mpr (fun a => ae_mem_atomProb_pos_le_one (μ := μ) hm (hQ a))]
    with x hx
  exact hx (Q x) rfl

theorem ae_conditionalInfo_nonneg [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∀ᵐ x ∂μ, 0 ≤ conditionalInfo μ m Q x := by
  filter_upwards [ae_observedAtomProb_pos_le_one (μ := μ) hm hQ] with x hx
  exact neg_nonneg.mpr (Real.log_nonpos hx.1.le hx.2)

theorem ae_exp_neg_conditionalInfo [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∀ᵐ x ∂μ, Real.exp (-conditionalInfo μ m Q x) = observedAtomProb μ m Q x := by
  filter_upwards [ae_observedAtomProb_pos_le_one (μ := μ) hm hQ] with x hx
  rw [conditionalInfo, neg_neg, Real.exp_log hx.1]

theorem integrable_conditionalInfo [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    Integrable (conditionalInfo μ m Q) μ := by
  let f (a : Fin J) := {y | Q y = a}.indicator (fun x => -Real.log (atomProb μ m {y | Q y = a} x))
  have hint (a : Fin J) : Integrable (f a) μ := integrable_atomInfo hm (hQ a)
  apply (integrable_finsetSum Finset.univ (f := f) (fun i _ => hint i)).congr
  filter_upwards with x
  rw [Finset.sum_eq_single (Q x)]
  · exact indicator_of_mem (show x ∈ {y | Q y = Q x} from rfl) _
  · intro a _ ha
    exact indicator_of_notMem (show x ∉ {y | Q y = a} from Ne.symm ha) _
  · simp

/-- Lévy's upward theorem for finite-partition information, including
strict positivity of the observed limiting atom before taking logs. -/
theorem ae_tendsto_conditionalInfo [IsFiniteMeasure μ] (ℱ : Filtration ℕ mΩ)
    (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∀ᵐ x ∂μ, Tendsto (fun j => conditionalInfo μ (ℱ j) Q x) atTop
      (𝓝 (conditionalInfo μ (⨆ n, ℱ n) Q x)) := by
  have hlim : (⨆ n, ℱ n) ≤ mΩ := iSup_le ℱ.le
  have ht (a : Fin J) := tendsto_ae_condExp (μ := μ) (ℱ := ℱ)
    ({y | Q y = a}.indicator (1 : Ω → ℝ))
  filter_upwards [ae_all_iff.mpr ht, ae_observedAtomProb_pos_le_one (μ := μ) hlim hQ]
    with x hx hp
  exact ((Real.continuousAt_log hp.1.ne').tendsto.comp (hx (Q x))).neg

end CriticalAMO
