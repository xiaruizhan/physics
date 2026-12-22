module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Open covers of spectra of strongly continuous self-adjoint families

For each compact test set in the resolvent, the inverses are uniformly bounded.
The corresponding lower bounds on vectors persist under strong operator limits.
-/

@[expose] public section

namespace CriticalAMO

open scoped NNReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

theorem isUnit_of_lower_bound {T : V →L[ℂ] V} (hT : IsSelfAdjoint T)
    {n : ℕ} (h : ∀ u : V, ‖u‖ ≤ (n : ℝ) * ‖T u‖) : IsUnit T := by
  have ha : AntilipschitzWith (n : ℝ≥0) T :=
    T.antilipschitz_of_bound (by simpa using h)
  rw [ContinuousLinearMap.isUnit_iff_bijective,
    ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, _, ha⟩
  rw [Submodule.topologicalClosure_eq_top_iff]
  exact hT.isSymmetric.orthogonal_range.trans (LinearMap.ker_eq_bot.mpr ha.injective)

private theorem compact_subset_resolventSet_iff {T : V →L[ℂ] V} (hT : IsSelfAdjoint T)
    {K : Set ℝ} (hK : IsCompact K) :
    K ⊆ resolventSet ℝ T ↔
      ∃ n : ℕ, ∀ E ∈ K, ∀ u : V, ‖u‖ ≤ (n : ℝ) * ‖E • u - T u‖ := by
  constructor
  · intro h
    have hc : ContinuousOn (resolvent T) K := by
      intro E hE
      have hc' : Continuous (fun t : ℝ => algebraMap ℝ (V →L[ℂ] V) t - T) := by
        fun_prop
      exact ((NormedRing.inverse_continuousAt (h hE).unit).comp_of_eq
        (hc'.continuousAt (x := E)) rfl).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    obtain ⟨n, hn⟩ := exists_nat_gt C
    refine ⟨n, fun E hE u => ?_⟩
    have hinv : resolvent T E * (algebraMap ℝ (V →L[ℂ] V) E - T) = 1 :=
      (spectrum.resolvent_eq_iff_mul_right_eq_one (h hE)).mp rfl
    calc
      ‖u‖ = ‖resolvent T E (E • u - T u)‖ := by
        change ‖u‖ = ‖(resolvent T E * (algebraMap ℝ (V →L[ℂ] V) E - T)) u‖
        rw [hinv]
        rfl
      _ ≤ ‖resolvent T E‖ * ‖E • u - T u‖ := (resolvent T E).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hC E hE).trans hn.le) (norm_nonneg _)
  · rintro ⟨n, hn⟩ E hE
    exact isUnit_of_lower_bound ((IsSelfAdjoint.algebraMap _ (.all E)).sub hT) (hn E hE)

variable (A : ℝ → V →L[ℂ] V) (hsa : ∀ x, IsSelfAdjoint (A x))
    (hc : ∀ u : V, Continuous (fun x => A x u)) (hb : ∀ x, ‖A x‖ ≤ 4)

include hsa hc hb

/-- The parameters for which an open set covers the spectrum form an Fσ set. -/
theorem isGδ_compl_spectrum_subset_open {U : Set ℝ} (hU : IsOpen U) :
    IsGδ {x | spectrum ℝ (A x) ⊆ U}ᶜ := by
  let K := Set.Icc (-4 : ℝ) 4 ∩ Uᶜ
  have hK : IsCompact K := isCompact_Icc.inter_right hU.isClosed_compl
  have heq (x : ℝ) : spectrum ℝ (A x) ⊆ U ↔ K ⊆ resolventSet ℝ (A x) := by
    constructor
    · intro hx E hE
      exact spectrum.notMem_iff.mp (fun h => hE.2 (hx h))
    · intro hx E hE
      have hE' : E ∈ Set.Icc (-4 : ℝ) 4 := abs_le.mp (by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem hE).trans (hb x))
      by_contra h
      exact hE (hx ⟨hE', h⟩)
  simp_rw [heq, fun x => compact_subset_resolventSet_iff (hsa x) hK,
    Set.ofPred_exists, Set.compl_iUnion]
  apply IsGδ.iInter_of_isOpen
  intro n
  rw [isOpen_compl_iff]
  simp_rw [Set.ofPred_forall]
  exact isClosed_iInter fun E => isClosed_iInter fun _ => isClosed_iInter fun u =>
    isClosed_le continuous_const (continuous_const.mul (continuous_const.sub (hc u)).norm)

/-- Measurability of open-cover tests, using only continuity on fixed vectors. -/
theorem measurable_spectrum_subset_open {U : Set ℝ} (hU : IsOpen U) :
    MeasurableSet {x | spectrum ℝ (A x) ⊆ U} :=
  (isGδ_compl_spectrum_subset_open A hsa hc hb hU).measurableSet.of_compl

end CriticalAMO
