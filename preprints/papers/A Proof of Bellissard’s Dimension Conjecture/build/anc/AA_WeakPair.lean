module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Analysis.Complex.Basic

/-! # A compact, closed graph for simultaneous weak moment constraints -/

@[expose] public section
noncomputable section
namespace CriticalAMO.WeakPair
open MeasureTheory Set Filter
open scoped Topology

variable {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
  [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [T2Space X]

omit [T2Space X] in
private theorem diff_bound (μ : ProbabilityMeasure X) (f g : C(X, ℂ)) :
    dist (∫ x, f x ∂(μ : Measure X)) (∫ x, g x ∂(μ : Measure X)) ≤ dist f g := by
  rw [dist_eq_norm, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    dist_eq_norm]
  have h : ∀ᵐ x ∂(μ : Measure X), ‖f x - g x‖ ≤ ‖f-g‖ :=
    ae_of_all _ fun x => (f - g).norm_coe_le_norm x
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

omit [T2Space X] in
theorem joint_integral {f : P × X → ℂ} (hf : Continuous f) :
    Continuous (fun w : P × ProbabilityMeasure X =>
      ∫ x, f (w.1,x) ∂(w.2 : Measure X)) := by
  let F : C(P, C(X, ℂ)) := ContinuousMap.curry ⟨f, hf⟩
  rw [continuous_iff_continuousAt]
  intro w
  have hl := (F.continuous.comp (continuous_fst (Y := ProbabilityMeasure X))).tendsto w
  have hμ := ProbabilityMeasure.tendsto_integral_of_compactSpace (F w.1)
    ((continuous_snd (X := P)).tendsto w)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hd : Tendsto (fun u : P × ProbabilityMeasure X =>
      dist (F u.1) (F w.1) +
        dist (∫ x, F w.1 x ∂(u.2 : Measure X)) (∫ x, F w.1 x ∂(w.2 : Measure X)))
      (𝓝 w) (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hl).add
      (tendsto_iff_dist_tendsto_zero.mp hμ)
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) hd
  exact (dist_triangle _ _ _).trans (add_le_add (diff_bound u.2 (F u.1) (F w.1)) le_rfl)

/-- No countability restriction on the family of test functions.
Compactness is used only in the probability coordinate. -/
theorem closed_moments {ι : Type*} {L R : ι → P × X → ℂ}
    (hl : ∀ i, Continuous (L i)) (hr : ∀ i, Continuous (R i)) :
    IsClosed {p : P | ∃ μ : ProbabilityMeasure X, ∀ i,
      (∫ x, L i (p,x) ∂(μ : Measure X)) = ∫ x, R i (p,x) ∂(μ : Measure X)} := by
  let A : ι → Set (P × ProbabilityMeasure X) := fun i => {w |
    (∫ x, L i (w.1,x) ∂(w.2 : Measure X)) = ∫ x, R i (w.1,x) ∂(w.2 : Measure X)}
  have hA : IsClosed (⋂ i, A i) :=
    isClosed_iInter fun i => isClosed_eq (joint_integral (hl i)) (joint_integral (hr i))
  convert isClosedMap_fst_of_compactSpace _ hA using 1
  ext p
  simp [A]

end CriticalAMO.WeakPair
