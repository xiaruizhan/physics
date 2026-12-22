module

public import AA_MonodromyStep

/-! # Bounded transfer orbits with a fixed or variable phase -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter MeasureTheory
open Tangent (Mat)
open FrameSection (Vec)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

def Orbit (h x : ℝ) (M : ℂ → Mat) (u : ℤ → Vec) : Prop :=
  ∀ n : ℤ, u (n+1) = M ((x + n*h : ℝ) : ℂ) *ᵥ u n

def BoundedAt (h x : ℝ) (M : ℂ → Mat) : Prop :=
  ∃ (u : ℤ → Vec) (C : ℝ), Orbit h x M u ∧ (∀ n, ‖u n‖ ≤ C) ∧ u 0 ≠ 0

def Spectrum (h : ℝ) (M : ℂ → Mat) : Prop := ∃ x, BoundedAt h x M

end CriticalAMO.Monodromy
