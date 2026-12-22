module

public import AA_AntiDecayChart

/-! # The scalar data for the two regularized problems (R4–R5)

The coefficient functions b and E are unshifted. At the upper pole
the first row of the inverse companion matrix is always (0,1).
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open HalfShift HalfShift.Chart
open FrameSection (Vec)
open scoped Real

def shift (τ : ℝ) (g : ℂ → ℂ) (z : ℂ) := g (z + pt 0 τ)

def pole (h : ℝ) (z : ℂ) := Complex.exp (-(z/h)^2)/z

def residue (τ : ℝ) (b E : ℂ → ℂ) : Vec :=
  if τ < 0 then ![E 0,-b 0] else ![0,1]

def polarPart (h τ : ℝ) (b E : ℂ → ℂ) (j : Fin 2) (y : ℂ) :=
  pole h y * (![1,0] : Vec) j + pole h (y - pt 0 (2*τ)) * residue τ b E j

def forcing (h τ : ℝ) (b E : ℂ → ℂ) (j : Fin 2) (x : ℝ) :=
  -Chart.difference h (shift τ b) (shift τ E) (shift τ (polarPart h τ b E j)) x

structure Regularized (h τ : ℝ) (b E f u : ℂ → ℂ) (j : Fin 2) : Prop where
  strip : ∃ C, OnStrip u (-h) h C (3*π)
  solve : ∀ x, Chart.difference h (shift τ b) (shift τ E) u x = forcing h τ b E j x
  value : ∀ y : ℂ, |y.im-τ| ≤ h/4 → polarPart h τ b E j y + u (y - pt 0 τ) = f y

def Side (h τ : ℝ) : Prop := τ = -(h/2) ∨ τ = h/2

theorem Side.abs_eq {h τ : ℝ} (ht : Side h τ) (hh : 0 < h) : |τ| = h/2 := by
  rcases ht with rfl|rfl <;> simp <;> positivity

theorem shift_ratio (U : Laurent) (h τ : ℝ) :
    shift τ (ratio U h 0) = ratio U h τ := by
  funext z
  simp [shift,ratio,prev]

theorem shift_companion (U V : Laurent) (h τ : ℝ) (ζ : ℂ) :
    shift τ (companion U V h 0 ζ) = companion U V h τ ζ := by
  funext z
  simp [shift,companion,ratio,prev,Harper.coeff]

theorem shift_diagonal (h τ : ℝ) (ζ : ℂ) :
    shift τ (Harper.diagonal h ζ) = Harper.coeff h τ ζ := rfl

end CriticalAMO.AntiDecay
