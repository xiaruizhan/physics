module

public import AA_Operator
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # Phase independence for the critical almost Mathieu operator

We measure phase in turns. Shifts give conjugate operators along the orbit of
the irrational rotation. For each energy the set of phases whose spectrum
contains it is closed, so this orbit suffices to identify the whole spectrum.
-/

@[expose] public section

noncomputable section

namespace CriticalAMO

open scoped NNReal

/-- The phase-dependent operator, with diagonal `2 cos(2π(n α + θ))`. -/
def phaseH (α θ : ℝ) : Space →L[ℂ] Space :=
  (shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap +
    lp.mapCLM 2 (fun n : ℤ => cosineMultiplier (2 * Real.pi * (n * α + θ)))
      (by norm_num : (0 : ℝ) ≤ 2) (fun _ => norm_cosineMultiplier_le _)

theorem phaseH_apply (α θ : ℝ) (u : Space) (n : ℤ) :
    phaseH α θ u n = u (n + 1) + u (n - 1) +
      ((2 * Real.cos (2 * Real.pi * (n * α + θ)) : ℝ) : ℂ) * u n := by
  rw [sub_eq_add_neg]
  rfl

@[simp] theorem phaseH_zero (α : ℝ) : phaseH α 0 = H α := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  rw [phaseH_apply, H_apply, add_zero, ← mul_assoc]

theorem phaseH_add_int (α θ : ℝ) (k : ℤ) : phaseH α (θ + k) = phaseH α θ := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  rw [phaseH_apply, phaseH_apply, ← add_assoc (n * α), mul_add, mul_comm _ (k : ℝ),
    Real.cos_add_int_mul_two_pi]

/-- The infinite-volume estimate is uniform in the lattice site and the frequency. -/
theorem norm_phaseH_sub_le (α θ φ : ℝ) :
    ‖phaseH α θ - phaseH α φ‖ ≤ 4 * Real.pi * ‖θ - φ‖ := by
  have hK : 0 ≤ 4 * Real.pi * ‖θ - φ‖ := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro u
  have hcos (n : ℤ) :
      |2 * Real.cos (2 * Real.pi * (n * α + θ)) -
        2 * Real.cos (2 * Real.pi * (n * α + φ))| ≤ 4 * Real.pi * ‖θ - φ‖ := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (by norm_num)).trans ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul,
      abs_of_pos (by positivity : 0 < 2 * Real.pi), Real.norm_eq_abs]
    exact le_of_eq (by ring)
  conv_rhs => rw [← abs_of_nonneg hK, ← Real.norm_eq_abs, ← norm_smul]
  apply lp.norm_mono (by simp)
  intro n
  change ‖phaseH α θ u n - phaseH α φ u n‖ ≤ ‖(4 * Real.pi * ‖θ - φ‖) • u n‖
  rw [phaseH_apply, phaseH_apply, add_sub_add_left_eq_sub, ← sub_mul, norm_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_right (hcos n) (norm_nonneg _)

theorem continuous_phaseH (α : ℝ) : Continuous (phaseH α) := by
  have h : LipschitzWith ⟨4 * Real.pi, by positivity⟩ (phaseH α) :=
    lipschitzWith_iff_norm_sub_le.mpr (norm_phaseH_sub_le α)
  exact h.continuous

/-- The translation by k has inverse translation by -k. -/
def shiftUnit (k : ℤ) : (Space →L[ℂ] Space)ˣ where
  val := (shift k).toContinuousLinearMap
  inv := (shift (-k)).toContinuousLinearMap
  val_inv := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext n
    change u (n + k + -k) = u n
    simp
  inv_val := by
    apply ContinuousLinearMap.ext
    intro u
    apply lp.ext
    funext n
    change u (n + -k + k) = u n
    simp

/-- Spatial conjugation by an integer shift rotates the phase by `k α`. -/
theorem phaseH_covariance (α θ : ℝ) (k : ℤ) :
    phaseH α (θ + k * α) = shiftUnit k * phaseH α θ * (shiftUnit k)⁻¹ := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  change phaseH α (θ + k * α) u n = phaseH α θ (shift (-k) u) (n + k)
  rw [phaseH_apply, phaseH_apply, shift_apply, shift_apply, shift_apply,
    show n + k + 1 + -k = n + 1 by omega, show n + k - 1 + -k = n - 1 by omega,
    add_neg_cancel_right, Int.cast_add, add_mul, add_assoc (n * α), add_comm (k * α)]

section Spectrum

variable (R : Type*) [CommSemiring R] [Algebra R (Space →L[ℂ] Space)]

/-- Closedness is in the *phase* variable, with energy held fixed. -/
theorem isClosed_phase_mem_spectrum (α : ℝ) (E : R) :
    IsClosed {θ : ℝ | E ∈ spectrum R (phaseH α θ)} := by
  have hc : Continuous (fun θ => algebraMap R (Space →L[ℂ] Space) E - phaseH α θ) :=
    continuous_const.sub (continuous_phaseH α)
  exact nonunits.isClosed.preimage hc

theorem spectrum_phaseH_subset {α : ℝ} (hα : Irrational α) (θ φ : ℝ) :
    spectrum R (phaseH α θ) ⊆ spectrum R (phaseH α φ) := by
  intro E hE
  have hd : Dense (AddSubgroup.closure {α, (1 : ℝ)} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using hα)
  have hs : IsClosed {t : ℝ | E ∈ spectrum R (phaseH α (θ + t))} :=
    (isClosed_phase_mem_spectrum R α E).preimage (continuous_const.add continuous_id)
  have hsub : (AddSubgroup.closure {α, (1 : ℝ)} : Set ℝ) ⊆
      {t : ℝ | E ∈ spectrum R (phaseH α (θ + t))} := by
    intro t ht
    obtain ⟨k, m, rfl⟩ := AddSubgroup.mem_closure_pair.mp ht
    rw [Set.mem_ofPred_eq, zsmul_eq_mul, zsmul_eq_mul, mul_one, ← add_assoc,
      phaseH_add_int, phaseH_covariance, spectrum.units_conjugate]
    exact hE
  simpa using closure_minimal hsub hs (hd (φ - θ))

/-- For irrational frequency the spectrum is independent of phase, including
the exceptional phases one would miss with a merely almost-sure argument. -/
theorem spectrum_phaseH_eq {α : ℝ} (hα : Irrational α) (θ φ : ℝ) :
    spectrum R (phaseH α θ) = spectrum R (phaseH α φ) :=
  Set.Subset.antisymm (spectrum_phaseH_subset R hα θ φ) (spectrum_phaseH_subset R hα φ θ)

/-- In particular the zero-phase model gives the full irrational spectrum. -/
theorem spectrum_phaseH {α : ℝ} (hα : Irrational α) (θ : ℝ) :
    spectrum R (phaseH α θ) = spectrum R (H α) := by
  simpa using spectrum_phaseH_eq R hα θ 0

end Spectrum

end CriticalAMO
