module

public import AA_StabilityActual
public import AA_StabilityLocal

/-! # The oriented ordinary passage relation, before taking coordinate quotients -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Monodromy
open Tangent (Mat)

def Passage (h : ℝ) (p q : Point) : Prop :=
  ∃ c : Build h p, ∃ W E s t X, c.IsOrdinary W ∧
    ChartTransition.Standard c.D.F W E s t X ∧
    Orientation.Oriented h (c.D.F.lift W) p q s t E

end CriticalAMO.Stability
