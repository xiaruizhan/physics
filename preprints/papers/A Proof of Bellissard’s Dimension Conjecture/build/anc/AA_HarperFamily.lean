module

public import AA_GalerkinDifference

/-! # Actual Harper equation: energy dependence is polynomial in the weak system -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open HalfShift AntiDecay Set
open scoped Real

def source (h τ : ℝ) (j : Fin 2) (z : ℂ) :=
  forcing h τ (fun _ => 1) (Harper.diagonal h z) j

variable {h τ : ℝ} {j : Fin 2}

theorem quadratic_op (h τ : ℝ) (u : Trial) (z : ℂ) (x : ℝ) :
    harperOp h τ z u x = (1-z^2) * harperOp h τ 0 u x +
      (z^2+z)/2 * harperOp h τ 1 u x + (z^2-z)/2 * harperOp h τ (-1) u x := by
  simp only [harperOp,op,LinearMap.coe_mk,AddHom.coe_mk,Chart.difference,
    Harper.coeff,Harper.diagonal]
  ring

theorem quadratic_source (h τ : ℝ) (j : Fin 2) (z : ℂ) (x : ℝ) :
    source h τ j z x = (1-z^2) * source h τ j 0 x +
      (z^2+z)/2 * source h τ j 1 x + (z^2-z)/2 * source h τ j (-1) x := by
  by_cases ht : τ < 0 <;> fin_cases j <;>
    simp [source,forcing,AntiDecay.shift,Chart.difference,polarPart,residue,ht,Harper.diagonal] <;>
    ring

def bound (C h : ℝ) (z : ℂ) := 4*C/h * (1+‖z‖)^2

theorem harper_family :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < 1/8 → ∀ τ, Side h τ → ∀ j,
      Family h (1/4) Barrier.domain (harperOp h τ) (source h τ j) (bound C h) := by
  obtain ⟨C,hC,hf⟩ := harper_forcing
  refine ⟨C,hC,fun h hh hs τ ht j => ?_⟩
  have hl (z : ℂ) : MeasureTheory.MemLp (source h τ j z) 2 := (hf h hh hs τ ht j z).1
  refine ⟨fun _ hz => harper_coercive hh hs ht hz,fun z _ => hl z,?_,?_,?_,?_⟩
  · intro z _
    apply (hf h hh hs τ ht j z).2.trans_eq
    unfold bound
    field_simp
  · intro z _
    unfold bound
    positivity
  · intro u hu v hv
    exact (quadratic_test (G := fun z => harperOp h τ z v)
      (line_lp hh hu) (harper_lp hh hv τ) (quadratic_op h τ v)).differentiableOn
  · intro u hu
    exact (quadratic_test (line_lp hh hu) hl (quadratic_source h τ j)).differentiableOn

end CriticalAMO.Galerkin
