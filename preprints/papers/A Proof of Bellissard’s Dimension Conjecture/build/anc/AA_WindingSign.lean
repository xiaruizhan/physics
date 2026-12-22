module

public import AA_WindingRotation

/-! # Tracking projective signs in logarithmic lifts -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

def Signed (A B : Mat) : Prop := A = B ∨ A = -B

variable {A B C D : Mat}

theorem Signed.refl (A : Mat) : Signed A A := .inl rfl

theorem Signed.mul (ha : Signed A B) (hb : Signed C D) : Signed (A*C) (B*D) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [Signed]

theorem Signed.symm (ha : Signed A B) : Signed B A := by
  rcases ha with rfl|rfl <;> simp [Signed]

theorem Signed.trans (ha : Signed A B) (hb : Signed B C) : Signed A C := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [Signed]

theorem Signed.err_eq (ha : Signed A B) (hb : Signed C D) : err A C = err B D := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    simp [err,ratio,lin_neg]

theorem Signed.lin_sq (ha : Signed A B) : lin A ^ 2 = lin B ^ 2 := by
  rcases ha with rfl|rfl <;> simp [lin_neg]

structure Rel (X Y : Lift) (s : ℝ) : Prop where
  mat : Signed X.A Y.A
  angle : X.l.im = Y.l.im + s

namespace Rel
variable {X Y W Z : Lift} {s t : ℝ}

theorem refl (X : Lift) : Rel X X 0 := ⟨Signed.refl _,by simp⟩

theorem mul (hx : Rel X Y s) (hw : Rel W Z t) : Rel (X*W) (Y*Z) (s+t) := by
  refine ⟨hx.mat.mul hw.mat,?_⟩
  simp only [Lift.mul_l,add_im,hx.angle,hw.angle,hx.mat.err_eq hw.mat]
  ring

theorem trans (hx : Rel X Y s) (hw : Rel Y W t) : Rel X W (s+t) := by
  exact ⟨hx.mat.trans hw.mat,by rw [hx.angle,hw.angle]; ring⟩

theorem integral {P Q : ℝ → Lift} (cp : Continuous (fun x => (P x).l))
    (cq : Continuous (fun x => (Q x).l)) (ha : ∀ x, Signed (P x).A (Q x).A) :
    ∃ a : ℤ, ∀ x, Rel (P x) (Q x) (a*π) := by
  let v := fun x => 2*((P x).l-(Q x).l)
  have cv : Continuous v := continuous_const.mul (cp.sub cq)
  have hv (x : ℝ) : exp (v x) = 1 := by
    unfold v
    rw [two_mul,exp_add,← sq,exp_sub,div_pow,(P x).exp_l,(Q x).exp_l,(ha x).lin_sq,
      div_self (pow_ne_zero _ (Q x).direct.ne)]
  obtain ⟨a,ha'⟩ := exp_eq_one_iff.mp (hv 0)
  refine ⟨a,fun x => ⟨ha x,?_⟩⟩
  have he := congrArg Complex.im ((log_const cv hv x 0).trans ha')
  simp [v] at he
  linarith

end Rel

def flip (A : Mat) : Mat := !![A 0 0, -A 1 0; -A 0 1, A 1 1]

@[simp] theorem flip_flip (A : Mat) : flip (flip A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip]

theorem flip_mul (A B : Mat) : flip (A*B) = flip B * flip A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem Signed.flip (ha : Signed A B) : Signed (flip A) (flip B) := by
  rcases ha with rfl|rfl
  · exact .inl rfl
  right
  ext i j
  fin_cases i <;> fin_cases j <;> simp [RealWinding.flip]

theorem Signed.transpose (ha : Signed A B) : Signed Aᵀ Bᵀ := by
  rcases ha with rfl|rfl <;> simp [Signed]

theorem Direct.flip (ha : Direct A) : Direct (flip A) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [RealWinding.flip,ha.real _ _]
  · have hd : (RealWinding.flip A).det = A.det := by
      simp [det_fin_two,RealWinding.flip,mul_comm]
    rw [hd]
    exact ha.pos

theorem Direct.transpose (ha : Direct A) : Direct Aᵀ :=
  ⟨fun i j => ha.real j i,by rw [det_transpose]; exact ha.pos⟩

@[simp] theorem lin_flip (A : Mat) : lin (flip A) = lin A := by
  simp [lin,flip]
  ring

theorem IsReal.lin_transpose (ha : IsReal A) : lin Aᵀ = conj (lin A) := by
  simp [lin,ha _ _,map_ofNat]
  ring

@[fun_prop] theorem flip_cont : Continuous flip := by unfold flip; fun_prop

def Lift.flip (X : Lift) : Lift := ⟨RealWinding.flip X.A,X.direct.flip,X.l,
  by rw [X.exp_l,lin_flip]⟩

def Lift.transpose (X : Lift) : Lift := ⟨X.Aᵀ,X.direct.transpose,conj X.l,
  by rw [exp_conj,X.exp_l,X.direct.real.lin_transpose]⟩

end CriticalAMO.RealWinding
