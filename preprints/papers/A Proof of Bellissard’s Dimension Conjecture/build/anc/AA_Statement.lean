module

public import AA_Solution

/-! # A standalone statement with no project-specific terms in its type -/

@[expose] public section
open MeasureTheory Set
open scoped ENNReal

/-- The operator is exhibited, not hypothesized. Its coordinate values
determine it uniquely on the whole Hilbert space. -/
theorem critical_almostMathieu_dimension :
    ∃ c : ℝ≥0∞, c ≤ 1 ∧
    ∀ᵐ α ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ θ : ℝ,
      ∃ A : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        (∀ u n, A u n = u (n + 1) + u (n - 1) +
          ((2 * Real.cos (2 * Real.pi * (n * α + θ)) : ℝ) : ℂ) * u n) ∧
        dimH (spectrum ℂ A) = c := by
  obtain ⟨c,hc⟩ := CriticalAMO.bellissard
  have hw : ∀ᵐ α ∂CriticalAMO.Gauss.law, CriticalAMO.dimension α = c :=
    CriticalAMO.Gauss.law_ac.ae_le hc
  obtain ⟨β,hβ⟩ := hw.exists
  refine ⟨c,?_,?_⟩
  · rw [← hβ]
    exact (dimH_mono (subset_univ (CriticalAMO.energies β))).trans_eq Real.dimH_univ
  filter_upwards [hc,CriticalAMO.ae_irrational_frequency] with α hα hi θ
  exact ⟨CriticalAMO.phaseH α θ,CriticalAMO.phaseH_apply α θ,
    (CriticalAMO.dimension_any_phase hi θ).trans hα⟩
