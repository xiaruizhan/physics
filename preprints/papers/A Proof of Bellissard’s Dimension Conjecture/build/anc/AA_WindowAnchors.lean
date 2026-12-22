module

public import AA_AntiDecayRecovery
public import AA_HarperSamples

/-! # Uniform anchored samples on a fixed complex parameter window (R7) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open HalfShift.Chart
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

def Point.params (p : Point) : Params := AntiDecay.complexify (p.e,p.s,p.k)

/-- One family B for every test curve, with a common bound and
a right normalization at the same point for all the samples. -/
def WindowAnchors {J : Type*} (h : ℝ) (S : Set Params) (K : ℝ)
    (p : J → Point) (c : ∀ j, Construction h (p j).e (p j).s (p j).k)
    (W : J → ℂ → Mat) : Prop :=
  ∀ y : ℂ, |y.re| ≤ h → -3*h/4 ≤ y.im → y.im ≤ -h/4 →
    ∃ B : Params → Mat,
      (∀ γ : ℂ → Params, Differentiable ℂ γ → AnalyticOnNhd ℂ (B ∘ γ) (γ ⁻¹' S)) ∧
      (∀ z ∈ S, ‖B z‖ ≤ K) ∧
      ∀ j, B (p j).params = AntiDecay.relativeInput (c j) (W j) y

end CriticalAMO.Monodromy
