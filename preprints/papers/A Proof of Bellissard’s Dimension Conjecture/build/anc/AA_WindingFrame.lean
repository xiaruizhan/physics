module

public import AA_WindingLabels
public import AA_WindingSign

/-! # The sign of the real frame in the two translations -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open LabelLattice RealWinding Matrix Set
open Tangent (Mat)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

/-- Real coordinates of the two input loops. Both signs are allowed
pointwise, and the output origin may be shifted. -/
structure Frame (h α : ℝ) (M N : Loop) (B : ℝ → Mat) : Prop where
  cont : Continuous B
  real : ∀ x, IsReal (B x)
  inv : ∀ x, (B x).det ≠ 0
  left : ∀ x, Signed (B (x+h)) ((M x).A * B x)
  right : ∀ x, Signed (B (x+1)) (B x * (N (x/h+α)).Aᵀ)

namespace Frame
variable {h α : ℝ} {M N : Loop} {B : ℝ → Mat} (a : Frame h α M N B)

def J : Mat := !![1,0;0,-1]

theorem J_real : IsReal J := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [J]

theorem J_right (A : Mat) : Aᵀ * J = J * RealWinding.flip A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,RealWinding.flip,Matrix.mul_apply,Fin.sum_univ_two]

include a

theorem det_ne (x : ℝ) : (B x).det.re ≠ 0 := by
  intro hx
  exact a.inv x (Complex.ext hx (a.real x).det_im)

theorem det_cont : Continuous (fun x => (B x).det.re) := by
  have hb := a.cont
  simp only [det_fin_two]
  fun_prop

theorem direct (hs : 0 < (B 0).det.re) (x : ℝ) : Direct (B x) := by
  refine ⟨a.real x,?_⟩
  exact isPreconnected_univ.lt_of_ne a.det_cont.continuousOn
    (fun y _ => a.det_ne y) ⟨0,mem_univ _,hs⟩ (mem_univ x)

theorem reversed (hs : (B 0).det.re < 0) (x : ℝ) : Direct (B x * J) := by
  refine ⟨(a.real x).mul J_real,?_⟩
  have ht : 0 < -(B x).det.re := isPreconnected_univ.lt_of_ne a.det_cont.neg.continuousOn
    (fun y _ => neg_ne_zero.mpr (a.det_ne y)) ⟨0,mem_univ _,neg_pos.mpr hs⟩ (mem_univ x)
  rw [det_mul,show J.det = -1 by simp [J,det_fin_two],mul_neg_one,Complex.neg_re]
  exact ht

theorem rev_left (x : ℝ) : Signed (B (x+h) * J) ((M x).A * (B x * J)) := by
  rw [← mul_assoc]
  exact (a.left x).mul (Signed.refl J)

theorem rev_right (x : ℝ) :
    Signed (B (x+1) * J) (B x * J * RealWinding.flip (N (x/h+α)).A) := by
  simpa only [mul_assoc,J_right] using (a.right x).mul (Signed.refl J)

end Frame
end CriticalAMO.Winding
