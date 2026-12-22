module

public import AA_GreenBridge
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-! # One column of the Green function in a finite spectral gap -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  [CompleteSpace X] [FiniteDimensional ℂ X] [Nontrivial X]

omit [Nontrivial X] in
theorem eig_of_spectral {A : X →L[ℂ] X} {z : ℂ} (hz : z ∈ spectrum ℂ A) :
    ∃ v : X, v ≠ 0 ∧ A v = z • v := by
  let B := algebraMap ℂ (X →L[ℂ] X) z - A
  by_contra! hn
  have hi : Function.Injective B := by
    change Function.Injective B.toLinearMap
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    change z • v - A v = 0 at hv
    change v = 0
    exact by_contradiction (fun h => hn v h (sub_eq_zero.mp hv).symm)
  exact hz (ContinuousLinearMap.isUnit_iff_bijective.mpr
    ⟨hi,(LinearMap.injective_iff_surjective (f := B.toLinearMap)).mp hi⟩)

theorem green_gap {A : X →L[ℂ] X} (hA : IsSelfAdjoint A) {ε : ℝ} (hε : 0 < ε)
    (hg : ∀ e : ℝ, (∃ v : X, v ≠ 0 ∧ A v = (e : ℂ) • v) → ε ≤ |e|)
    (x : X) : ∃ v : X, A v = x ∧ ‖v‖ ≤ ε⁻¹ * ‖x‖ := by
  have hu : IsUnit A := by
    by_contra h
    have hz : (0:ℂ) ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff]
      simpa using h
    have ht := hg 0 (by simpa using eig_of_spectral hz)
    simp only [abs_zero] at ht
    exact hε.not_ge ht
  let U := hu.unit
  have hs : IsSelfAdjoint U := Units.ext (show star A = A from hA)
  have hs' : IsSelfAdjoint (↑U⁻¹ : X →L[ℂ] X) :=
    congrArg (fun a : (X →L[ℂ] X)ˣ => a.val) hs.inv.star_eq
  obtain ⟨z,hz,he⟩ := spectrum.exists_eNorm_eq_spectralRadius (↑U⁻¹ : X →L[ℂ] X)
  rw [hs'.spectralRadius_eq_nnNorm] at he
  have hzn : ‖z‖ = ‖(↑U⁻¹ : X →L[ℂ] X)‖ := by
    simpa using congrArg ENNReal.toReal he
  rw [← spectrum.map_inv] at hz
  have hz' : z⁻¹ ∈ spectrum ℂ A := hz
  have hreal := hA.mem_spectrum_eq_re hz'
  have he' := hg (z⁻¹).re (by rw [← hreal]; exact eig_of_spectral hz')
  have hn : ‖(↑U⁻¹ : X →L[ℂ] X)‖ ≤ ε⁻¹ := by
    rw [← hzn]
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hreal, norm_inv] at he'
    simpa using one_div_le_one_div_of_le hε he'
  refine ⟨(↑U⁻¹ : X →L[ℂ] X) x, ?_, ?_⟩
  · change ((U.val * (↑U⁻¹ : X →L[ℂ] X)) x) = x
    rw [Units.mul_inv]
    rfl
  exact ((↑U⁻¹ : X →L[ℂ] X).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
end

end CriticalAMO.Harper
