module

public import AA_Measurable
public import AA_Ergodic

/-! # A single one-sided frequency comparison is necessary and sufficient -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric
open scoped ENNReal

/-- Parabolic generator of the modular action on the unit interval. -/
def shear (x : ℝ) : ℝ := x / (1 + x)

theorem dimension_shear {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    dimension (shear x) = dimension (1 / (1 + x)) := by
  have hp : 0 < 1 + x := add_pos one_pos hx.1
  have he : shear x = 1 - 1 / (1 + x) := by
    unfold shear
    field_simp
    ring
  rw [he, dimension_reflection]

theorem bellissard_iff_one_branch : Bellissard ↔
    ∀ᵐ x ∂frequencies, dimension x ≤ dimension (1 / (1 + x)) := by
  constructor
  · rintro ⟨c, hc⟩
    have hb := GaussBranches.branch_ae (a := 1) (by decide) hc
    simp only [Nat.cast_one] at hb
    filter_upwards [hc, hb] with x h h' using le_of_eq (h.trans h'.symm)
  · exact ae_const_of_reflection_le_first_branch measurable_dimension dimension_reflection

theorem bellissard_iff_shear : Bellissard ↔
    ∀ᵐ x ∂frequencies, dimension x ≤ dimension (shear x) := by
  rw [bellissard_iff_one_branch]
  apply Filter.eventually_congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [dimension_shear hx]

theorem not_bellissard_iff_drop : ¬ Bellissard ↔
    0 < frequencies {x | dimension (shear x) < dimension x} := by
  rw [bellissard_iff_shear, ae_iff, pos_iff_ne_zero]
  simp only [not_le]

end CriticalAMO
