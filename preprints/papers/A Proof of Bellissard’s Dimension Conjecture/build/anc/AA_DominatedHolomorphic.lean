module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic.Linarith

/-! # Holomorphic dependence under an integral from estimates on values

The integrands may only be defined by meaningful formulas on an open
parameter set. Outside it no measurability in the integration variable
is assumed. The derivative is recovered by directional difference quotients.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Dominated
open Metric Filter MeasureTheory Set
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {F : P → ℝ → ℂ} {S : Set P} {z : P}

theorem directional (hS : IsOpen S) (hz : z ∈ S)
    (hm : ∀ y ∈ S, AEStronglyMeasurable (F y) volume)
    (hd : ∀ x : ℝ, DifferentiableAt ℂ (fun y => F y x) z) (v : P) :
    AEStronglyMeasurable (fun x => fderiv ℂ (fun y => F y x) z v) volume := by
  classical
  let g (t : ℂ) := z + t • v
  have hg : HasDerivAt g v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℂ)).smul_const v).const_add z
  have h₀ : g 0 = z := by simp [g]
  let Q (t : ℂ) (x : ℝ) := if g t ∈ S then t⁻¹ • (F (g t) x - F z x) else 0
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ)) (f := Q)
  · intro t
    by_cases ht : g t ∈ S
    · simp only [Q,ite_eq_left ht]
      exact ((hm _ ht).sub (hm _ hz)).const_smul t⁻¹
    simp only [Q,ite_eq_right ht]
    exact aestronglyMeasurable_const
  apply ae_of_all
  intro x
  have hd' := (hd x).hasFDerivAt.comp_hasDerivAt_of_eq _ hg h₀.symm
  apply (hasDerivAt_iff_tendsto_slope_zero.mp hd').congr'
  have h := (hg.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ)))
  filter_upwards [h.eventually (hS.eventually_mem (h₀.symm ▸ hz : g 0 ∈ S))] with t ht
  simp only [Q,ite_eq_left ht,Function.comp_apply,zero_add,h₀]

theorem derivative_measurable [FiniteDimensional ℂ P] (hS : IsOpen S) (hz : z ∈ S)
    (hm : ∀ y ∈ S, AEStronglyMeasurable (F y) volume)
    (hd : ∀ x : ℝ, DifferentiableAt ℂ (fun y => F y x) z) :
    AEStronglyMeasurable (fun x => fderiv ℂ (fun y => F y x) z) volume := by
  let b := Module.finBasis ℂ P
  let L (x : ℝ) := fderiv ℂ (fun y => F y x) z
  have hr : L = fun x => ∑ i, (L x (b i)) • (b.coord i).toContinuousLinearMap := by
    funext x
    ext y : 1
    rw [_root_.sum_apply]
    have he := congrArg (L x) (b.sum_repr y)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    refine he.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    exact mul_comm _ _
  change AEStronglyMeasurable L volume
  rw [hr]
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    (directional hS hz hm hd (b i)).smul aestronglyMeasurable_const

/-- A uniform bound for the values suffices; no differentiability
of the dominating function in either variable is needed. -/
theorem integral_holomorphic [FiniteDimensional ℂ P] (hS : IsOpen S)
    (hi : ∀ y ∈ S, Integrable (F y))
    (hd : ∀ x : ℝ, DifferentiableOn ℂ (fun y => F y x) S)
    {b : ℝ → ℝ} (hb : Integrable b) (hle : ∀ y ∈ S, ∀ x, ‖F y x‖ ≤ b x) :
    DifferentiableOn ℂ (fun z => ∫ x, F z x) S := by
  intro z hz
  obtain ⟨R,hR,hs⟩ := Metric.isOpen_iff.mp hS z hz
  have hr : 0 < R/2 := by positivity
  have hsub : ball z (R/2) ⊆ S :=
    (ball_subset_ball (by linarith : R/2 ≤ R)).trans hs
  have hm (y) (hy : y ∈ S) := (hi _ hy).aestronglyMeasurable
  have ha (y) (hy : y ∈ S) (x) :=
    (hd x).differentiableAt (hS.mem_nhds hy)
  apply DifferentiableAt.differentiableWithinAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := fun y x => fderiv ℂ (fun t => F t x) y)
    (ball_mem_nhds z hr) ((hS.eventually_mem hz).mono hm) (hi z hz)
    (derivative_measurable hS hz hm (ha _ hz)) ?_ ((hb.const_mul 2).div_const (R/2))
    (ae_of_all _ fun x y hy => (ha _ (hsub hy) x).hasFDerivAt)).differentiableAt
  apply ae_of_all
  intro x y hy
  have hy' : ball y (R/2) ⊆ S := by
    intro w hw
    apply hs
    apply mem_ball.mpr
    linarith [dist_triangle w y z,mem_ball.mp hw,mem_ball.mp hy]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball ((hd x).mono hy') _ hr
  intro w hw
  rw [mem_closedBall,dist_eq_norm]
  exact (norm_sub_le _ _).trans (by linarith [hle y (hsub hy) x,hle w (hy' hw) x])

end CriticalAMO.Dominated
