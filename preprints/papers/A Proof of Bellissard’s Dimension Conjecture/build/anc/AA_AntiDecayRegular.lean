module

public import AA_AntiDecayTail

/-! # Both scalar equations after pole subtraction (R3–R5)

The analytic numerator has the opposite sign on each imaginary shift.
The denominator reverses it. Only the regular difference is ever used
as a test function for coercivity.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open HalfShift
open FrameSection (Vec)
open scoped Real

variable {h τ : ℝ} {g b E : ℂ → ℂ} {j : Fin 2} {z : ℂ}

def weighted (h : ℝ) (g : ℂ → ℂ) (z : ℂ) := g z / divisor h z

def regularPart (h τ : ℝ) (b E g : ℂ → ℂ) (j : Fin 2) :=
  regular h g (pt 0 (2*τ)) ((![1,0] : Vec) j) (residue τ b E j)

theorem regular_part_eq (hh : 0 < h) (ht : Side h τ) (hz : divisor h z ≠ 0)
    (b E g : ℂ → ℂ) (j : Fin 2) :
    regularPart h τ b E g j z = weighted h g z - polarPart h τ b E j z :=
  regular_eq _ _ (ht.at_q hh).1 hz

def Recurrence (h : ℝ) (b E g : ℂ → ℂ) (z : ℂ) : Prop :=
  g (z + pt 0 (-h)) + b z * g (z + pt 0 h) + E z * g z = 0

theorem weighted_eq (hh : 0 < h) (he : Recurrence h b E g z) :
    weighted h g (z + pt 0 (-h)) + b z * weighted h g (z + pt 0 h) -
      E z * weighted h g z = 0 := by
  simp only [weighted,divisor_sub hh,divisor_add hh,div_neg]
  unfold Recurrence at he
  rw [mul_neg,← mul_div_assoc,← mul_div_assoc,← neg_add,← add_div,sub_eq_add_neg,
    ← neg_add,← add_div,he,zero_div,neg_zero]

theorem regular_part_solve (hh : 0 < h) (ht : Side h τ) (x : ℝ)
    (he : Recurrence h b E g (x + pt 0 τ)) (j : Fin 2) :
    Chart.difference h (shift τ b) (shift τ E) (shift τ (regularPart h τ b E g j)) x =
      forcing h τ b E j x := by
  have hn := ht.line_ne hh x
  have h₁ : divisor h ((x + pt 0 τ) + pt 0 (-h)) ≠ 0 := by
    rw [divisor_sub hh]; exact neg_ne_zero.mpr hn
  have h₂ : divisor h ((x + pt 0 τ) + pt 0 h) ≠ 0 := by
    rw [divisor_add hh]; exact neg_ne_zero.mpr hn
  have hx (a : ℝ) : pt x a + pt 0 τ = (x + pt 0 τ) + pt 0 a := by
    rw [← pt_add,add_right_comm]
  simp only [forcing,Chart.difference,shift,hx,regular_part_eq hh ht h₁,
    regular_part_eq hh ht h₂,regular_part_eq hh ht hn]
  linear_combination weighted_eq hh he

theorem regularized (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hg : Differentiable ℂ g) (hw : Growth h g)
    (h₀ : g 0 = (![1,0] : Vec) j) (hq : g (pt 0 (2*τ)) = -residue τ b E j)
    (he : ∀ x : ℝ, Recurrence h b E g (x + pt 0 τ)) :
    Regularized h τ b E (weighted h g) (shift τ (regularPart h τ b E g j)) j where
  strip := regular_strip hh hs ht hg h₀ hq hw
  solve x := regular_part_solve hh ht x (he x) j
  value y hy := by
    rw [shift,sub_add_cancel,regular_part_eq hh ht (ht.center_ne hh hy),add_sub_cancel]

end CriticalAMO.AntiDecay
