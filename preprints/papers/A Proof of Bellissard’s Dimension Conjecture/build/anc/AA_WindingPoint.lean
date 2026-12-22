module

public import AA_WindingFrame
public import AA_WindingScale

/-! # From two actual lifted loops and a real frame to the pointwise label law -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open LabelLattice RealWinding Matrix Set
open Tangent (Mat)
open scoped Real Topology Matrix.Norms.Elementwise

variable {h h' α x y : ℝ} {d : ℤ} {M N : Loop} {B : ℝ → Mat}

def rotation (M : Loop) (h : ℝ) := M.U h / π

theorem tail_eq (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1) :
    Int.fract (1/h) = h' := by
  rw [one_div,ha,Int.fract_intCast_add,Int.fract_eq_self.mpr ht]

namespace Frame
variable (a : Frame h α M N B)
include a

theorem positive_rate (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1)
    (hs : (B 0).det.re < 0) : Match h' (rotation N h') (rotation M h / h) := by
  obtain ⟨i,j,he⟩ := scale_flip (α:=α) hh M N (B:=fun x => B x * J)
    (a.cont.mul continuous_const) (a.reversed hs) a.rev_left a.rev_right
  rw [tail_eq ha ht] at he
  exact rotation_match hh ha he

theorem negative_rate (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1)
    (hs : 0 < (B 0).det.re) : Match h' (rotation N h') (-(rotation M h / h)) := by
  obtain ⟨i,j,he⟩ := scale_transpose hh M N a.cont (a.direct hs) a.left a.right
  rw [tail_eq ha ht] at he
  simpa only [rotation,neg_div,neg_neg] using (rotation_match hh ha he).neg

theorem oriented (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1)
    (hs : (B 0).det.re < 0) (hx : Match h x (rotation M h))
    (hy : Match h' y (rotation N h')) : Match h' y (x/h) :=
  (hy.trans (a.positive_rate hh ha ht hs)).trans (hx.scale hh ha).symm

/-- For the positive label convention L = -R of LabelLattice. -/
theorem positive_label (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1)
    (hs : (B 0).det.re < 0) (hx : Match h x (-(rotation M h)))
    (hy : Match h' y (-(rotation N h'))) : Match h' y (x/h) := by
  have hr := (a.positive_rate hh ha ht hs).neg
  rw [← neg_div] at hr
  exact (hy.trans hr).trans (hx.scale hh ha).symm

/-- Without coherent orientations one still gets the pointwise signed
congruence. Even the local choices of labels may have independent signs. -/
theorem label (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1)
    (hx : Either h x (rotation M h)) (hy : Either h' y (rotation N h')) :
    Either h' y (x/h) := by
  have hr : Either h' (rotation N h') (rotation M h / h) := by
    rcases (a.det_ne 0).lt_or_gt with hs|hs
    · exact .inl (a.positive_rate hh ha ht hs)
    exact .inr (a.negative_rate hh ha ht hs)
  exact (hy.trans hr).trans (hx.scale hh ha).symm

end Frame
end CriticalAMO.Winding
