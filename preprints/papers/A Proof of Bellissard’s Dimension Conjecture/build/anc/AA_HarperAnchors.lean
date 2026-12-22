module

public import AA_AntiDecayBounds
public import AA_ChartSymmetry
public import AA_ReflectBarrier

/-! # Relative samples of a Harper family (R7)

The same zero-height base point is used at every sample.
No analytic dependence of the constructed frames on energy is assumed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

def HarperAnchors (h : ℝ) (c : ∀ E : ℝ, -1 < E → Construction h E (-1) 0)
    (W : ∀ E : ℝ, -1 < E → ℂ → Mat) : Prop :=
  ∀ y : ℂ, |y.re| ≤ h → -3*h/4 ≤ y.im → y.im ≤ -h/4 →
    ∃ B : ℂ → Mat, AnalyticOnNhd ℂ B Barrier.domain ∧
      (∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → ‖B z‖ ≤ K*(1+‖z‖)^m) ∧
      ∀ (E : ℝ) (he : -1 < E), B E =
        (c E he).D.F.lift (W E he) (AntiDecay.point h y) *
          ((c E he).D.F.lift (W E he) (AntiDecay.point h 0))⁻¹

end CriticalAMO.Monodromy
