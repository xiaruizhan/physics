module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The critical almost Mathieu operator, at phase zero

The hopping terms are bilateral translations of ℓ²(ℤ,ℂ), and the diagonal term
is multiplication by the real sequence `2 cos(2π n α)`.
-/

@[expose] public section

noncomputable section

namespace CriticalAMO

open scoped ENNReal InnerProductSpace

/-- The Hilbert space of square-summable complex sequences indexed by ℤ. -/
abbrev Space := lp (fun _ : ℤ => ℂ) 2

instance instNontrivialSpace : Nontrivial Space := by
  refine ⟨⟨(lp.single 2 (0 : ℤ) (1 : ℂ) : Space), 0, ?_⟩⟩
  intro h
  have := congrArg (fun u : Space => u 0) h
  simp at this

/-- The bilateral shift `u(n) ↦ u(n+k)`. -/
def shift (k : ℤ) : Space →ₗᵢ[ℂ] Space where
  toFun u := ⟨fun n => u (n + k), memℓp_gen <|
    (Equiv.addRight k).summable_iff.mpr (u.memℓp.summable (by simp))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    rw [lp.norm_eq_tsum_rpow (by simp), lp.norm_eq_tsum_rpow (by simp)]
    exact congrArg (fun t : ℝ => t ^ (1 / (2 : ℝ≥0∞).toReal))
      ((Equiv.addRight k).tsum_eq (fun n => ‖u n‖ ^ (2 : ℝ≥0∞).toReal))

@[simp] theorem shift_apply (k : ℤ) (u : Space) (n : ℤ) :
    shift k u n = u (n + k) := rfl

theorem inner_shift (k : ℤ) (u v : Space) :
    ⟪shift k u, v⟫_ℂ = ⟪u, shift (-k) v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  conv_rhs => rw [← (Equiv.addRight k).tsum_eq]
  simp

/-- The real potential at critical coupling. -/
def potential (α : ℝ) (n : ℤ) : ℝ := 2 * Real.cos (2 * Real.pi * n * α)

theorem abs_two_cos_le (x : ℝ) : |2 * Real.cos x| ≤ 2 := by
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)

theorem abs_potential_le (α : ℝ) (n : ℤ) : |potential α n| ≤ 2 := abs_two_cos_le _

/-- The single-site multiplier, with the argument measured in radians. -/
def cosineMultiplier (x : ℝ) : ℂ →L[ℂ] ℂ :=
  ((2 * Real.cos x : ℝ) : ℂ) • ContinuousLinearMap.id ℂ ℂ

theorem norm_cosineMultiplier_le (x : ℝ) : ‖cosineMultiplier x‖ ≤ 2 := by
  rw [cosineMultiplier, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  exact abs_two_cos_le _

/-- Multiplication by the critical cosine potential. -/
def diagonal (α : ℝ) : Space →L[ℂ] Space :=
  lp.mapCLM 2 (fun n : ℤ => cosineMultiplier (2 * Real.pi * n * α))
    (by norm_num : (0 : ℝ) ≤ 2) (fun _ => norm_cosineMultiplier_le _)

@[simp] theorem diagonal_apply (α : ℝ) (u : Space) (n : ℤ) :
    diagonal α u n = (potential α n : ℂ) * u n := rfl

theorem norm_diagonal_le (α : ℝ) : ‖diagonal α‖ ≤ 2 :=
  lp.norm_mapCLM_le 2 (fun n : ℤ => cosineMultiplier (2 * Real.pi * n * α))
    (by norm_num : (0 : ℝ) ≤ 2) (fun _ => norm_cosineMultiplier_le _)

theorem inner_diagonal (α : ℝ) (u v : Space) :
    ⟪diagonal α u, v⟫_ℂ = ⟪u, diagonal α v⟫_ℂ := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  change ⟪(potential α n : ℂ) • u n, v n⟫_ℂ = ⟪u n, (potential α n : ℂ) • v n⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- The almost Mathieu operator at critical coupling λ = 1 and phase θ = 0. -/
def H (α : ℝ) : Space →L[ℂ] Space :=
  (shift 1).toContinuousLinearMap + (shift (-1)).toContinuousLinearMap + diagonal α

theorem H_apply (α : ℝ) (u : Space) (n : ℤ) :
    H α u n = u (n + 1) + u (n - 1) +
      ((2 * Real.cos (2 * Real.pi * n * α) : ℝ) : ℂ) * u n := by
  rw [sub_eq_add_neg]
  rfl

theorem norm_H_le (α : ℝ) : ‖H α‖ ≤ 4 := by
  have h (k : ℤ) : ‖(shift k).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp
  unfold H
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (h 1) (h (-1)))) (norm_diagonal_le α)).trans ?_)
  norm_num

theorem isSelfAdjoint_H (α : ℝ) : IsSelfAdjoint (H α) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  change ⟪shift 1 u + shift (-1) u + diagonal α u, v⟫_ℂ =
    ⟪u, shift 1 v + shift (-1) v + diagonal α v⟫_ℂ
  simp only [inner_add_left, inner_add_right, inner_shift, inner_diagonal, neg_neg]
  rw [add_comm ⟪u, shift (-1) v⟫_ℂ]

/-- Passing to the real spectrum loses no energies of this complex operator. -/
theorem complex_spectrum_H (α : ℝ) :
    spectrum ℂ (H α) = Complex.ofReal '' spectrum ℝ (H α) := by
  have hmem (x : ℝ) : Complex.ofReal x ∈ spectrum ℂ (H α) ↔ x ∈ spectrum ℝ (H α) :=
    spectrum.algebraMap_mem_iff ℂ (a := H α) (r := x)
  apply Set.Subset.antisymm
  · intro z hz
    have hreal := (isSelfAdjoint_H α).mem_spectrum_eq_re hz
    exact ⟨z.re, (hmem z.re).mp (hreal ▸ hz), hreal.symm⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact (hmem E).mpr hE

theorem nonempty_spectrum_H (α : ℝ) : (spectrum ℝ (H α)).Nonempty := by
  simpa only [complex_spectrum_H, Set.image_nonempty] using spectrum.nonempty (H α)

/-- For a fixed vector the squared coordinate differences are dominated by
the summable sequence `(4 ‖u(n)‖)²`, independently of both frequencies. -/
theorem continuous_diagonal_apply (u : Space) :
    Continuous (fun α : ℝ => diagonal α u) := by
  apply continuous_iff_continuous_dist.mpr
  simp_rw [dist_eq_norm, lp.norm_eq_tsum_rpow (p := 2) (by simp)]
  refine Continuous.rpow_const ?_ (fun _ => Or.inr (by positivity))
  refine continuous_tsum ?_ (((4 : ℂ) • u).memℓp.summable (by simp)) ?_
  · intro n
    simp only [FunLike.coe_sub, Pi.sub_apply, diagonal_apply, potential]
    fun_prop
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply Real.rpow_le_rpow (norm_nonneg _) _ ENNReal.toReal_nonneg
    change ‖(potential x.1 n : ℂ) * u n - (potential x.2 n : ℂ) * u n‖ ≤
      ‖(4 : ℂ) * u n‖
    rw [← sub_mul, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add (abs_potential_le x.1 n)
      (abs_potential_le x.2 n)).trans ?_)
    norm_num

/-- Strong operator continuity of the critical Hamiltonian in the frequency. -/
theorem continuous_H_apply (u : Space) : Continuous (fun α : ℝ => H α u) :=
  continuous_const.add (continuous_diagonal_apply u)

/-- Adding an integer to the frequency does not change the operator. -/
theorem H_add_int (α : ℝ) (k : ℤ) : H (α + k) = H α := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  rw [H_apply, H_apply, show 2 * Real.pi * n * (α + k) =
    2 * Real.pi * n * α + ((n * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]

theorem H_neg (α : ℝ) : H (-α) = H α := by
  apply ContinuousLinearMap.ext
  intro u
  apply lp.ext
  funext n
  rw [H_apply, H_apply, mul_neg, Real.cos_neg]

theorem H_one_sub (α : ℝ) : H (1 - α) = H α := by
  simpa [sub_eq_add_neg, add_comm, H_neg] using H_add_int (-α) 1

end CriticalAMO
