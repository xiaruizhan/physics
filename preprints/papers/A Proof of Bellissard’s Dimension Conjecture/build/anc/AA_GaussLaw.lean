module

public import AA_Measurable
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith

/-! # The Gauss probability and its logarithmic moments -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Filter Set Real
open scoped ENNReal Topology

def digit (x : ℝ) : ℕ := ⌊x⁻¹⌋₊

def step (x : ℝ) : ℝ := x⁻¹ - digit x

def weight (x : ℝ) : ℝ := (1 / (1 + x)) / log 2

def law : Measure ℝ := frequencies.withDensity (fun x => ENNReal.ofReal (weight x))

theorem measurable_digit : Measurable digit := measurable_id.inv.nat_floor

theorem measurable_cast_digit : Measurable (fun x => (digit x : ℝ)) :=
  (measurable_of_countable (f := fun n : ℕ => (n : ℝ))).comp measurable_digit

theorem measurable_step : Measurable step := measurable_id.inv.sub measurable_cast_digit

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem weight_pos {x : ℝ} (hx : 0 ≤ x) : 0 < weight x :=
  div_pos (one_div_pos.mpr (add_pos_of_pos_of_nonneg one_pos hx)) log_two_pos

theorem law_ac : law ≪ frequencies := withDensity_absolutelyContinuous _ _

theorem frequencies_ac : frequencies ≪ law := by
  refine withDensity_absolutelyContinuous' ?_ ?_
  · unfold weight
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (ENNReal.ofReal_pos.mpr (weight_pos hx.1.le)).ne'

theorem ae_mem : ∀ᵐ x ∂law, x ∈ Ioo (0 : ℝ) 1 :=
  law_ac.ae_le (ae_restrict_mem measurableSet_Ioo)

theorem ae_irrational : ∀ᵐ x ∂law, Irrational x := law_ac.ae_le ae_irrational_frequency

/-- Exact Gauss mass of an interval, including intervals abutting the
endpoints of the unit interval. -/
theorem law_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    law (Ioo a b) = ENNReal.ofReal ((log (1+b) - log (1+a)) / log 2) := by
  have hsub : Ioo a b ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo ha hb
  have hc : ContinuousOn weight (Icc a b) := by
    unfold weight
    refine ContinuousOn.div_const ?_ _
    refine continuousOn_const.div (continuousOn_const.add continuousOn_id) ?_
    exact fun x hx => ne_of_gt (add_pos_of_pos_of_nonneg one_pos (ha.trans hx.1))
  have hi : IntegrableOn weight (Ioo a b) volume :=
    hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hpos : 0 ≤ᵐ[volume.restrict (Ioo a b)] weight :=
    (ae_restrict_mem measurableSet_Ioo).mono fun x hx => (weight_pos (ha.trans hx.1.le)).le
  have ha' := add_pos_of_pos_of_nonneg one_pos ha
  have hb' := add_pos_of_pos_of_nonneg one_pos (ha.trans hab)
  rw [law, withDensity_apply _ measurableSet_Ioo, frequencies,
    Measure.restrict_restrict_of_subset hsub, ← ofReal_integral_eq_lintegral_ofReal hi hpos,
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab]
  unfold weight
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_comp_add_left (fun x : ℝ => 1 / x) 1,
    integral_one_div_of_pos ha' hb', Real.log_div hb'.ne' ha'.ne']

instance : IsProbabilityMeasure law := by
  constructor
  have hfull : law (Ioo 0 1) = 1 := by
    rw [law_Ioo le_rfl zero_le_one le_rfl, one_add_one_eq_two, add_zero, Real.log_one,
      sub_zero, div_self log_two_pos.ne', ENNReal.ofReal_one]
  exact (measure_congr (ae_eq_univ.mpr ae_mem)).symm.trans hfull

/-- A uniform density bound suffices for the logarithmic singularity. -/
theorem law_le : law ≤ ENNReal.ofReal (1 / log 2) • frequencies := by
  rw [← withDensity_const]
  refine withDensity_mono ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (one_div_le_one_div_of_le zero_lt_one (le_add_of_nonneg_right hx.1.le) |>.trans_eq
      (by simp)) log_two_pos.le)

theorem integrable_log_inv : Integrable (fun x => log (x⁻¹)) law := by
  have hi : Integrable log frequencies :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  simp_rw [Real.log_inv]
  exact (hi.neg.smul_measure ENNReal.ofReal_ne_top).mono_measure law_le

theorem integrable_log_digit : Integrable (fun x => log (1 + (digit x : ℝ))) law := by
  refine ((integrable_const (log 2)).add integrable_log_inv).mono'
    ((measurable_const.add measurable_cast_digit).log.aestronglyMeasurable) ?_
  filter_upwards [ae_mem] with x hx
  have h1 : 1 < x⁻¹ := (one_lt_inv₀ hx.1).mpr hx.2
  have hd : (digit x : ℝ) ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.1.le)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _)))]
  have hle := Real.log_le_log
    (show 0 < 1 + (digit x : ℝ) from add_pos_of_pos_of_nonneg one_pos (Nat.cast_nonneg _))
    (show 1 + (digit x : ℝ) ≤ 2 * x⁻¹ by linarith)
  rw [Real.log_mul (by norm_num) (inv_pos.mpr hx.1).ne'] at hle
  exact hle

/-- The (positive, finite) average logarithmic base expansion. -/
def χ : ℝ := ∫ x, log (x⁻¹) ∂law

theorem χ_pos : 0 < χ := by
  have hp : ∀ᵐ x ∂law, 0 < log (x⁻¹) :=
    ae_mem.mono fun _ hx => Real.log_pos ((one_lt_inv₀ hx.1).mpr hx.2)
  apply (integral_pos_iff_support_of_nonneg_ae
    (hp.mono fun _ h => h.le) integrable_log_inv).mpr
  have he : Function.support (fun x : ℝ => log (x⁻¹)) =ᵐ[law] univ :=
    ae_eq_univ.mpr (hp.mono fun _ h => h.ne')
  rw [measure_congr he, measure_univ]
  exact zero_lt_one

theorem digit_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < digit x :=
  (Nat.one_le_floor_iff _).mpr ((one_lt_inv₀ hx.1).mpr hx.2).le

theorem step_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) :
    step x ∈ Ioo (0 : ℝ) 1 ∧ Irrational (step x) := by
  have hirr : Irrational (step x) := hi.inv.sub_natCast (digit x)
  have hle : (digit x : ℝ) ≤ x⁻¹ := Nat.floor_le (inv_nonneg.mpr hx.1.le)
  have hlt : x⁻¹ < digit x + (1 : ℝ) := Nat.lt_floor_add_one _
  exact ⟨⟨lt_of_le_of_ne (sub_nonneg.mpr hle) hirr.ne_zero.symm,
    by unfold step; linarith⟩, hirr⟩

end CriticalAMO.Gauss
