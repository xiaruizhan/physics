module

public import AA_GaussTypical
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith

/-! # Square-root digits and prescribed two-step returns

The positive-measure target must be fixed before choosing the conull
set of sources. The countable family of preceding digit bounds is
simultaneous, with arbitrarily late returns for each bound.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Real Filter Set
open scoped Topology

theorem integrable_sqrt_digit : Integrable (fun x => sqrt (digit x : ℝ)) law := by
  have hi : Integrable (fun x => x ^ (-(1/2 : ℝ))) frequencies :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
  refine ((hi.smul_measure ENNReal.ofReal_ne_top).mono_measure law_le).mono'
    measurable_cast_digit.sqrt.aestronglyMeasurable ?_
  filter_upwards [ae_mem] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _),rpow_neg hx.1.le,
    ← sqrt_eq_rpow, ← sqrt_inv]
  exact sqrt_le_sqrt (Nat.floor_le (inv_nonneg.mpr hx.1.le))

def SqrtDigitBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (∑ i ∈ Finset.range n, Real.sqrt (digitPath α i : ℝ)) ≤ C * n

/-- A source-dependent bound valid for every prefix, not only along
a subsequence of rational convergents. -/
theorem ae_sqrtDigitBound : ∀ᵐ α ∂frequencies, SqrtDigitBound α := by
  apply frequencies_ac.ae_le
  filter_upwards [ae_tendsto_birkhoffSum_div ergodic_step integrable_sqrt_digit] with α hα
  obtain ⟨C,hC⟩ := hα.bddAbove_range
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun n => ?_⟩
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp
    ((hC (mem_range_self n)).trans (le_max_left _ _))

variable {S : Set ℝ} {B : ℕ}

/-- The full Gauss inverse branch carries a positive-measure target
to a positive-measure set of predecessors with small frequency. -/
theorem small_predecessor (hS : 0 < frequencies S) (hB : 0 < B) :
    0 < law (Iio (1 / (B:ℝ)) ∩ step ⁻¹' S) := by
  by_contra! hn
  have he := frequencies_ac.ae_le (measure_eq_zero_iff_ae_notMem.mp
    (nonpos_iff_eq_zero.mp hn))
  apply hS.ne'
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [GaussBranches.branch_ae hB he, ae_restrict_mem measurableSet_Ioo]
    with x hx hx' hxS
  apply hx
  exact ⟨one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hB) (lt_add_of_pos_right _ hx'.1),
    by rwa [mem_preimage,step_branch hB hx']⟩

private theorem ae_visit_once (hm : MeasurableSet S) (hs : 0 < law S) :
    ∀ᵐ x ∂law, ∃ i : ℕ, step^[i] x ∈ S := by
  have hi : Integrable (S.indicator (fun _ : ℝ => (1:ℝ))) law :=
    (integrable_const _).indicator hm
  filter_upwards [ae_tendsto_birkhoffSum_div ergodic_step hi] with x hx
  rw [integral_indicator_const _ hm, smul_eq_mul, mul_one] at hx
  have hp : 0 < law.real S := ENNReal.toReal_pos hs.ne' (measure_ne_top _ _)
  obtain ⟨n,hn⟩ := (hx.eventually (lt_mem_nhds hp)).exists
  by_contra! he
  have hz : birkhoffSum step (S.indicator (fun _ => (1:ℝ))) n x = 0 :=
    Finset.sum_eq_zero fun i _ => indicator_of_notMem (he i) _
  exact hn.ne (by rw [hz,zero_div])

/-- For a fixed measurable positive-measure target, a typical source
has arbitrarily late such returns, simultaneously for every B ≥ 1. -/
theorem ae_small_returns (hm : MeasurableSet S) (hs : 0 < frequencies S) :
    ∀ᵐ α ∂frequencies, ∀ B : ℕ, 0 < B → ∀ N : ℕ, ∃ i ≥ N,
      ratios α i < 1 / (B:ℝ) ∧ ratios α (i+1) ∈ S := by
  apply frequencies_ac.ae_le
  refine ae_all_iff.mpr fun B => ae_all_iff.mpr fun hB =>
    ae_all_iff.mpr fun N => ?_
  have he := (measurePreserving_step.iterate N).quasiMeasurePreserving.ae
    (ae_visit_once (measurableSet_Iio.inter (measurable_step hm)) (small_predecessor hs hB))
  filter_upwards [he] with α hα
  obtain ⟨i,hi⟩ := hα
  refine ⟨i+N,Nat.le_add_left _ _,?_⟩
  rw [ratios,ratios,Function.iterate_succ_apply',Function.iterate_add_apply]
  exact hi

theorem ae_arithmetic_returns (hm : MeasurableSet S) (hs : 0 < frequencies S) :
    ∀ᵐ α ∂frequencies, Typical α ∧ SqrtDigitBound α ∧
      ∀ B : ℕ, 0 < B → ∀ N : ℕ, ∃ i ≥ N,
        ratios α i < 1 / (B:ℝ) ∧ ratios α (i+1) ∈ S :=
  ae_typical.and (ae_sqrtDigitBound.and (ae_small_returns hm hs))


end CriticalAMO.Gauss
