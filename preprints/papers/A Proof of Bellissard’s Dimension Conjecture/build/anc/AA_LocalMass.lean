module

public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # Pointwise mass bounds at the projected points

For local dimensions, the good scales need not be uniform even on a
positive-measure set given in advance. No measurability of a chosen
radius function, or of the sets where it is bounded below, is required.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped NNReal ENNReal MeasureTheory Topology

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {K : Set X} {μ : Measure X} {d : ℝ≥0}

/-- For every exponent strictly below the threshold the pointwise
closed-ball inequality holds at all sufficiently small positive scales. -/
def LowerMassExponent (μ : Measure X) (x : X) (t : ℝ) : Prop :=
  ∀ d : ℝ≥0, 0 < d → (d : ℝ) < t →
    ∃ ρ : ℝ≥0∞, 0 < ρ ∧ ∀ r : ℝ≥0∞, 0 < r → r ≤ ρ →
      μ (closedEBall x r) ≤ r ^ (d : ℝ)

omit [BorelSpace X] in
private theorem include_zero_radius {x : X} {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hb : ∀ r : ℝ≥0∞, 0 < r → r ≤ ρ → μ (closedEBall x r) ≤ r ^ (d : ℝ)) :
    ∀ r : ℝ≥0∞, r ≤ ρ → μ (closedEBall x r) ≤ r ^ (d : ℝ) := by
  intro r hr
  rcases eq_or_lt_of_le (show (0 : ℝ≥0∞) ≤ r from zero_le) with h|h
  · subst r
    obtain ⟨w, -, hw, hw'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
    have ht : Tendsto (fun n => (w n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.mpr hw'
    apply ge_of_tendsto ((ENNReal.continuous_rpow_const (y := (d : ℝ))).tendsto 0 |>.comp ht)
    filter_upwards [ht.eventually (gt_mem_nhds hρ)] with n hn
    exact (measure_mono (closedEBall_subset_closedEBall zero_le)).trans
      (hb _ (ENNReal.coe_pos.mpr (hw n)) hn.le)
  exact hb _ h hr

/-- A mass distribution estimate with an a.e., point-dependent radius. -/
theorem le_dimH_of_local_mass (hm : 0 < μ K)
    (hb : ∀ᵐ x ∂μ, x ∈ K → ∃ ρ : ℝ≥0∞, 0 < ρ ∧
      ∀ r : ℝ≥0∞, 0 < r → r ≤ ρ → μ (closedEBall x r) ≤ r ^ (d : ℝ)) :
    (d : ℝ≥0∞) ≤ dimH K := by
  obtain ⟨S, hS, hD, h0, -⟩ := ENNReal.exists_countable_dense_no_zero_top
  have := hS.to_subtype
  let A : S → Set X := fun a => {x | x ∈ K ∧
    ∀ r : ℝ≥0∞, r ≤ a.val → μ (closedEBall x r) ≤ r ^ (d : ℝ)}
  have hsub : K ≤ᵐ[μ] ⋃ a, A a := by
    filter_upwards [hb] with x hx hxK
    obtain ⟨ρ, hρ, hw⟩ := hx hxK
    obtain ⟨a, ha, -, har⟩ := hD.exists_between hρ
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hxK, fun r hr =>
      include_zero_radius hρ hw r (hr.trans har.le)⟩
  obtain ⟨a, ha⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (hm.trans_le (measure_mono_ae hsub)).ne'
  have har : 0 < a.val := pos_iff_ne_zero.mpr (fun e => h0 (e ▸ a.property))
  apply le_dimH_of_hausdorffMeasure_ne_zero
  apply ne_of_gt
  refine ha.trans_le ?_
  rw [Measure.hausdorffMeasure_apply]
  apply le_iSup_of_le a.val
  apply le_iSup_of_le har
  refine le_iInf fun U => le_iInf fun hcov => le_iInf fun hdiam => ?_
  have hs : A a ⊆ ⋃ n, A a ∩ U n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx.1)
    exact mem_iUnion.mpr ⟨n, hx, hn⟩
  refine (measure_mono hs).trans ((measure_iUnion_le _).trans ?_)
  apply tsum_le_tsum
  intro n
  rcases (A a ∩ U n).eq_empty_or_nonempty with he|⟨x, hx, hxn⟩
  · simp [he]
  have hball : A a ∩ U n ⊆ closedEBall x (ediam (U n)) := by
    intro y hy
    exact mem_closedEBall.mpr (edist_le_ediam_of_mem hy.2 hxn)
  exact ((measure_mono hball).trans (hx.2 _ (hdiam n))).trans
    (le_iSup_of_le (show (U n).Nonempty from ⟨x, hxn⟩) le_rfl)

theorem ofReal_le_dimH_of_lowerMassExponent {t : ℝ} (hm : 0 < μ K)
    (hb : ∀ᵐ x ∂μ, x ∈ K → LowerMassExponent μ x t) :
    ENNReal.ofReal t ≤ dimH K := by
  by_contra! h
  obtain ⟨d, hd, hdt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hp := ENNReal.coe_pos.mp (zero_le.trans_lt hd)
  apply hd.not_ge
  apply le_dimH_of_local_mass hm
  filter_upwards [hb] with x hx hxK
  exact hx hxK d hp (by simpa using (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hdt)

end CriticalAMO
