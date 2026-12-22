module

public import AA_GaussLaw
public import AA_Ergodic
public import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The real Gauss map preserves its probability and is ergodic

Compute the mass of the inverse image of (0,t) by a telescoping
sum over all positive digits, then use the full-branch zero-one law.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Filter Set Real
open scoped ENNReal Topology

variable {t x : ℝ}

private def band (t : ℝ) (n : ℕ) : Set ℝ :=
  Ioo ((↑(n+1) : ℝ) + t)⁻¹ (↑(n+1) : ℝ)⁻¹

private def remMass (t : ℝ) (n : ℕ) : ℝ := log (1 + t / ↑(n+1)) / log 2

private theorem mem_band (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    x ∈ band t n ↔ x ∈ Ioo (0 : ℝ) 1 ∧ digit x = n+1 ∧ step x ∈ Ioo 0 t := by
  have ha : 1 ≤ (↑(n+1) : ℝ) := by simp
  have ha' : 0 < (↑(n+1) : ℝ) := zero_lt_one.trans_le ha
  have hb := add_pos_of_pos_of_nonneg ha' ht.1
  constructor
  · intro hx
    have hx0 := (inv_pos.mpr hb).trans hx.1
    have hx1 := hx.2.trans_le (inv_le_one_of_one_le₀ ha)
    have hlt := (inv_lt_comm₀ hb hx0).mp hx.1
    have hgt := (lt_inv_comm₀ hx0 ha').mp hx.2
    have hd : digit x = n + 1 :=
      (Nat.floor_eq_iff (inv_pos.mpr hx0).le).mpr
        ⟨hgt.le, hlt.trans_le (add_le_add_right ht.2 _)⟩
    refine ⟨⟨hx0, hx1⟩, hd, ?_⟩
    rw [step, hd]
    exact ⟨sub_pos.mpr hgt, sub_lt_iff_lt_add'.mpr hlt⟩
  · rintro ⟨hx, hd, hs⟩
    rw [step, hd] at hs
    exact ⟨(inv_lt_comm₀ hb hx.1).mpr (sub_lt_iff_lt_add'.mp hs.2),
      (lt_inv_comm₀ hx.1 ha').mpr (sub_pos.mp hs.1)⟩

private theorem log_identity {a : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    log (1 + a⁻¹) - log (1 + (a+t)⁻¹) =
      log (1 + t/a) - log (1 + t/(a+1)) := by
  rw [← Real.log_div (by positivity) (by positivity),
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp
  ring

private theorem law_band (ht : t ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    law (band t n) = ENNReal.ofReal (remMass t n - remMass t (n+1)) := by
  have ha : 1 ≤ (↑(n+1) : ℝ) := by simp
  have ha' : 0 < (↑(n+1) : ℝ) := zero_lt_one.trans_le ha
  have hb := add_pos_of_pos_of_nonneg ha' ht.1
  rw [band, law_Ioo (inv_pos.mpr hb).le (inv_anti₀ ha' (le_add_of_nonneg_right ht.1))
    (inv_le_one_of_one_le₀ ha), log_identity ha' ht.1, sub_div]
  simp only [remMass, Nat.cast_add, Nat.cast_one]

private theorem remMass_anti (ht : 0 ≤ t) (n : ℕ) :
    remMass t (n+1) ≤ remMass t n := by
  unfold remMass
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (by positivity) (add_le_add_right
      (div_le_div_of_nonneg_left ht (by positivity) (by norm_cast; omega)) _)) log_two_pos.le

private theorem remMass_lim (t : ℝ) : Tendsto (remMass t) atTop (𝓝 0) := by
  have hd := (tendsto_const_div_atTop_nhds_zero_nat t).comp (tendsto_add_atTop_nat 1)
  have hl := ((hd.const_add 1).log (by norm_num)).div_const (log 2)
  rw [add_zero, Real.log_one, zero_div] at hl
  exact hl

private theorem tsum_law_band (ht : t ∈ Icc (0 : ℝ) 1) :
    (∑' n, law (band t n)) = law (Ioo 0 t) := by
  have hl := ENNReal.tendsto_ofReal ((remMass_lim t).const_sub (remMass t 0))
  rw [sub_zero] at hl
  have h0 : ENNReal.ofReal (remMass t 0) = law (Ioo 0 t) := by
    rw [law_Ioo le_rfl ht.1 ht.2]
    simp [remMass]
  rw [h0] at hl
  refine tendsto_nhds_unique (ENNReal.tendsto_nat_tsum _) (hl.congr' ?_)
  filter_upwards with N
  simp_rw [law_band ht]
  rw [← Finset.sum_range_sub', ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => sub_nonneg.mpr (remMass_anti ht.1 i)

/-- The inverse branches are disjoint, and their masses telescope to
the required distribution function. Rational endpoints are omitted
on both sides by taking open intervals. -/
theorem map_step_Ioo (ht : t ∈ Icc (0 : ℝ) 1) :
    law.map step (Ioo 0 t) = law (Ioo 0 t) := by
  have he : step ⁻¹' Ioo 0 t =ᵐ[law] ⋃ n, band t n := by
    filter_upwards [ae_mem] with x hx
    rw [mem_preimage, mem_iUnion]
    constructor
    · intro hs
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (digit_pos hx).ne'
      exact ⟨n, (mem_band ht n).mpr ⟨hx, hn, hs⟩⟩
    · rintro ⟨n, hn⟩
      exact ((mem_band ht n).mp hn).2.2
  have hdis : Pairwise (Function.onFun Disjoint (band t)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun x hi hj => hij (Nat.succ.inj ?_)
    exact ((mem_band ht i).mp hi).2.1.symm.trans ((mem_band ht j).mp hj).2.1
  rw [Measure.map_apply measurable_step measurableSet_Ioo, measure_congr he,
    measure_iUnion hdis (fun _ => measurableSet_Ioo), tsum_law_band ht]

private theorem restrict_Iio {ρ : Measure ℝ} (h : ∀ᵐ x ∂ρ, x ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    ρ (Iio t) = ρ (Ioo 0 (min 1 t)) := by
  rw [← Ioo_inter_Iio]
  apply measure_congr
  filter_upwards [h] with x hx
  simp [hx]

theorem measurePreserving_step : MeasurePreserving step law law := by
  refine ⟨measurable_step, ext_of_generate_finite _ ?_ isPiSystem_Iio ?_ (by simp)⟩
  · exact BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio ℝ)
  · rintro _ ⟨t, rfl⟩
    have h : ∀ᵐ x ∂law.map step, x ∈ Ioo (0 : ℝ) 1 := by
      apply (mem_ae_iff_prob_eq_one measurableSet_Ioo).mpr
      rw [map_step_Ioo ⟨zero_le_one, le_rfl⟩]
      exact (mem_ae_iff_prob_eq_one measurableSet_Ioo).mp ae_mem
    rw [restrict_Iio h, restrict_Iio ae_mem]
    rcases le_total 0 (min 1 t) with ht | ht
    · exact map_step_Ioo ⟨ht, min_le_left _ _⟩
    · rw [Ioo_eq_empty_of_le ht, measure_empty, measure_empty]

theorem step_branch {a : ℕ} (ha : 0 < a) (hx : x ∈ Ioo (0 : ℝ) 1) :
    step (1 / ((a : ℝ) + x)) = x := by
  have hpos : 0 < (a : ℝ) + x := add_pos (Nat.cast_pos.mpr ha) hx.1
  have hd : ⌊(a : ℝ) + x⌋₊ = a :=
    (Nat.floor_eq_iff hpos.le).mpr
      ⟨le_add_of_nonneg_right hx.1.le, add_lt_add_right hx.2 _⟩
  rw [step, digit, one_div, inv_inv, hd, add_sub_cancel_left]

/-- Ergodicity of the concrete Gauss map, not an assumed property
of an abstract base. The full-branch zero-one law is for Lebesgue
measure, and absolute continuity transfers the conclusion. -/
theorem ergodic_step : Ergodic step law := by
  refine Ergodic.of_preimage_eq measurePreserving_step ?_
  intro S hS he
  have hs (a : ℕ) (ha : 0 < a) : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x ∈ S → 1 / ((a : ℝ) + x) ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx h
    rw [← he, mem_preimage, step_branch ha hx]
    exact h
  exact eventuallyEmptyOrUniv_iff.mpr
    ((GaussBranches.zero_one hS hs).imp (fun h => law_ac.ae_le h) (fun h => law_ac.ae_le h))

end CriticalAMO.Gauss
