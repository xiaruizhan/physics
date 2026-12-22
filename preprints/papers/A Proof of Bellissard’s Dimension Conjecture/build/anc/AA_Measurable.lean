module

public import AA_Content
public import AA_Resolvent
public import AA_Phase
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Bellissard's frequency question, with the actual infinite-volume operator -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric
open scoped ENNReal

def energies (α : ℝ) : Set ℝ := spectrum ℝ (H α)

def dimension (α : ℝ) : ℝ≥0∞ := dimH (energies α)

def frequencies : Measure ℝ := volume.restrict (Ioo 0 1)

/-- The target is the existence of a *single* dimension on a full Lebesgue set. -/
def Bellissard : Prop := ∃ c, ∀ᵐ α ∂frequencies, dimension α = c

theorem compact_energies (α : ℝ) : IsCompact (energies α) :=
  spectrum.isCompact _ _

theorem measurable_energies_subset (U : Set ℝ) (hU : IsOpen U) :
    MeasurableSet {α | energies α ⊆ U} :=
  measurable_spectrum_subset_open H isSelfAdjoint_H continuous_H_apply norm_H_le hU

theorem measurable_content (d : ℝ) : Measurable (fun α => openContent d (energies α)) :=
  measurable_openContent compact_energies measurable_energies_subset d

theorem measurable_dimension : Measurable dimension :=
  measurable_dimH_of_open_tests compact_energies measurable_energies_subset

theorem dimension_reflection (x : ℝ) : dimension (1 - x) = dimension x := by
  rw [dimension, dimension, energies, energies, H_one_sub]

theorem dimension_complex_spectrum (α : ℝ) :
    dimH (spectrum ℂ (H α)) = dimension α := by
  rw [complex_spectrum_H, Complex.isometry_ofReal.dimH_image]
  rfl

theorem dimension_any_phase {α : ℝ} (hα : Irrational α) (θ : ℝ) :
    dimH (spectrum ℂ (phaseH α θ)) = dimension α := by
  rw [spectrum_phaseH ℂ hα, dimension_complex_spectrum]

theorem ae_irrational_frequency : ∀ᵐ α ∂frequencies, Irrational α := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp only [Irrational, not_not, Set.ofPred_mem_eq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero volume

theorem bellissard_iff_all_phases : Bellissard ↔
    ∃ c, ∀ᵐ α ∂frequencies, ∀ θ : ℝ, dimH (spectrum ℂ (phaseH α θ)) = c := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    filter_upwards [hc, ae_irrational_frequency] with α ha hi θ
    exact (dimension_any_phase hi θ).trans ha
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    filter_upwards [hc, ae_irrational_frequency] with α ha hi
    exact (dimension_any_phase hi 0).symm.trans (ha 0)

end CriticalAMO
