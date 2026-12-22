module

public import AA_ConePairing
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Extension of continuous scalar tests for covariance

Approximate in the single finite positive measure
`T₊ (‖p‖ μ) + ‖q‖ ν`. This controls both errors, even for unbounded
integrable complex densities and a non-injective transport map.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConePairing
open MeasureTheory Matrix
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
  {p q f g : X → ℂ} {T : X → X} {M N A : X → Mat}

/-- Controlling the testing error without dividing by a complex density. -/
theorem Test.edist_integral_mul_le (hf : Test f) (hg : Test g) (hp : Integrable p μ) :
    edist (∫ x, f x * p x ∂μ) (∫ x, g x * p x ∂μ) ≤
      ∫⁻ x, ‖f x - g x‖ₑ ∂μ.withDensity (fun x => ‖p x‖ₑ) := by
  obtain ⟨u, hu⟩ := hf.2
  obtain ⟨v, hv⟩ := hg.2
  have hfp := hp.bdd_mul hf.1.aestronglyMeasurable (.of_forall hu)
  have hgp := hp.bdd_mul hg.1.aestronglyMeasurable (.of_forall hv)
  refine (edist_integral_le_lintegral_edist hfp hgp).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul₀ hp.aemeasurable.eNorm
    (hf.1.fun_sub hg.1).eNorm.aemeasurable]
  refine le_of_eq (lintegral_congr fun x => ?_)
  rw [eDist_eq_eNorm_sub, ← sub_mul, eNorm_mul, Pi.mul_apply, mul_comm]

variable [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [BorelSpace X]

/-- Continuous tests determine the transport identity for all bounded
Borel tests. Finiteness is needed only for the weighted measures. -/
theorem integral_test_eq_of_continuous (hT : Continuous T)
    (hp : Integrable p μ) (hq : Integrable q ν)
    (hc : ∀ g : X → ℂ, Continuous g →
      (∫ x, g (T x) * p x ∂μ) = ∫ x, g x * q x ∂ν) (hf : Test f) :
    (∫ x, f (T x) * p x ∂μ) = ∫ x, f x * q x ∂ν := by
  let P := μ.withDensity (fun x => ‖p x‖ₑ)
  let Q := ν.withDensity (fun x => ‖q x‖ₑ)
  have : IsFiniteMeasure P := isFiniteMeasure_withDensity
    (show (∫⁻ x, ‖p x‖ₑ ∂μ) < ∞ from hp.hasFiniteIntegral).ne
  have : IsFiniteMeasure Q := isFiniteMeasure_withDensity
    (show (∫⁻ x, ‖q x‖ₑ ∂ν) < ∞ from hq.hasFiniteIntegral).ne
  by_contra hne
  obtain ⟨ε, hε, hlt⟩ := exists_between (edist_pos.mpr hne)
  obtain ⟨g, hclose, _⟩ :=
    (hf.integrable (P.map T + Q)).exists_boundedContinuous_lintegral_sub_le hε.ne'
  have hg : Test (g : X → ℂ) := ⟨g.continuous.measurable, ‖g‖, g.norm_coe_le_norm⟩
  have hleft := (hf.comp hT.measurable).edist_integral_mul_le (hg.comp hT.measurable) hp
  have hright := hf.edist_integral_mul_le hg hq
  rw [lintegral_add_measure, lintegral_map (hf.1.fun_sub hg.1).eNorm hT.measurable] at hclose
  rw [hc g g.continuous] at hleft
  rw [edist_comm] at hright
  exact hlt.not_ge ((edist_triangle _ (∫ x, g x * q x ∂ν) _).trans
    ((add_le_add hleft hright).trans hclose))

/-- A continuous-test identity for constant matrix probes gives the full
covariance used in the diagonal and off-diagonal pairing arguments. -/
theorem covariant_of_continuous [IsFiniteMeasure μ]
    (hT : Continuous T) (hM : Density M) (hN : Density N) (hA : Density A)
    (hc : ∀ f : X → ℂ, Continuous f → ∀ C : Mat,
      (∫ x, f (T x) * (conj M N A x * C).trace ∂μ) =
        ∫ x, f x * (A x * C).trace ∂μ) :
    Covariant T M N μ A := by
  intro f hf C
  have hC : Density (fun _ : X => C) := fun _ _ => Test.const _
  exact integral_test_eq_of_continuous hT
    (((hA.conj hM hN).mul hC).trace.integrable μ) ((hA.mul hC).trace.integrable μ)
    (fun g hg => hc g hg C) hf

end CriticalAMO.ConePairing
