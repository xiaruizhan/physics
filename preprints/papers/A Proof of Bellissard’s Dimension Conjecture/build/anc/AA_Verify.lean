import AA_Statement

/- The exact target, outside the project namespace. -/
open MeasureTheory Set
open scoped ENNReal

#check CriticalAMO.bellissard
#check CriticalAMO.bellissard_all_phases
#print CriticalAMO.Bellissard
#print CriticalAMO.frequencies
#print CriticalAMO.dimension
#print CriticalAMO.energies
#print CriticalAMO.Space
#check CriticalAMO.H_apply
#check CriticalAMO.phaseH_apply
#check CriticalAMO.complex_spectrum_H

example : ∃ c : ℝ≥0∞, ∀ᵐ α ∂(volume.restrict (Ioo (0:ℝ) 1)), ∀ θ : ℝ,
    dimH (spectrum ℂ (CriticalAMO.phaseH α θ)) = c :=
  CriticalAMO.bellissard_all_phases

#print axioms CriticalAMO.phaseH_apply
#print axioms CriticalAMO.complex_spectrum_H
#print axioms CriticalAMO.Winding.actual_step
#print axioms CriticalAMO.Winding.geometry
#print axioms CriticalAMO.bellissard
#print axioms CriticalAMO.bellissard_all_phases
#print critical_almostMathieu_dimension
#print axioms critical_almostMathieu_dimension
