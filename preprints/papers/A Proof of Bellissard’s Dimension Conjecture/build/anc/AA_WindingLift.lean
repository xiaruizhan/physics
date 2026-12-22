module

public import AA_PhaseWinding

/-! # Logarithmic lifts of orientation-preserving real matrices -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {A B C : Mat}

theorem IsReal.mul (ha : IsReal A) (hb : IsReal B) : IsReal (A*B) := by
  intro i j
  simp [Matrix.mul_apply,Fin.sum_univ_two,ha _ _,hb _ _]

theorem IsReal.det_im (ha : IsReal A) : A.det.im = 0 := by
  simp [det_fin_two,ha.im]

theorem Direct.mul (ha : Direct A) (hb : Direct B) : Direct (A*B) := by
  refine ⟨ha.real.mul hb.real,?_⟩
  rw [Matrix.det_mul,Complex.mul_re,ha.real.det_im,zero_mul,sub_zero]
  exact mul_pos ha.pos hb.pos

theorem Direct.one : Direct 1 := by
  refine ⟨fun i j => ?_,by simp⟩
  simp [Matrix.one_apply]

@[simp] theorem lin_one : lin 1 = 1 := by norm_num [lin]

@[simp] theorem err_one (ha : Direct A) : err A 1 = 0 := by
  simp [err,ratio,ha.ne]

@[simp] theorem one_err (ha : Direct A) : err 1 A = 0 := by
  simp [err,ratio,ha.ne]

private theorem small_sum (ha : Direct A) (hb : Direct B) (hc : Direct C) :
    -π < (err A B + err (A*B) C).im ∧ (err A B + err (A*B) C).im ≤ π := by
  obtain ⟨u,v⟩ := abs_lt.mp (err_lt ha hb)
  obtain ⟨w,z⟩ := abs_lt.mp (err_lt (ha.mul hb) hc)
  rw [add_im]
  constructor <;> linarith

theorem err_assoc (ha : Direct A) (hb : Direct B) (hc : Direct C) :
    err A B + err (A*B) C = err B C + err A (B*C) := by
  obtain ⟨h₁,h₂⟩ := small_sum ha hb hc
  obtain ⟨u,v⟩ := abs_lt.mp (err_lt hb hc)
  obtain ⟨w,z⟩ := abs_lt.mp (err_lt ha (hb.mul hc))
  apply Complex.exp_inj_of_neg_pi_lt_of_le_pi h₁ h₂
    (by rw [add_im]; linarith) (by rw [add_im]; linarith)
  rw [exp_add,exp_add,err_exp ha hb,err_exp (ha.mul hb) hc,err_exp hb hc,
    err_exp ha (hb.mul hc),mul_assoc]
  field_simp [ha.ne,hb.ne,hc.ne,(ha.mul hb).ne,(hb.mul hc).ne]

structure Lift where
  A : Mat
  direct : Direct A
  l : ℂ
  exp_l : exp l = lin A

namespace Lift

@[ext] theorem ext {X Y : Lift} (ha : X.A = Y.A) (hl : X.l = Y.l) : X = Y := by
  cases X; cases Y; congr

instance : One Lift := ⟨⟨1,Direct.one,0,by simp⟩⟩
instance : Mul Lift := ⟨fun X Y => ⟨X.A * Y.A,X.direct.mul Y.direct,
  X.l + Y.l + err X.A Y.A,by
    rw [exp_add,exp_add,X.exp_l,Y.exp_l,err_exp X.direct Y.direct,
      mul_div_cancel₀ _ (mul_ne_zero X.direct.ne Y.direct.ne)]⟩⟩

@[simp] theorem one_A : (1 : Lift).A = 1 := rfl
@[simp] theorem one_l : (1 : Lift).l = 0 := rfl
@[simp] theorem mul_A (X Y : Lift) : (X*Y).A = X.A * Y.A := rfl
@[simp] theorem mul_l (X Y : Lift) : (X*Y).l = X.l + Y.l + err X.A Y.A := rfl

instance : Monoid Lift where
  one_mul X := by ext1 <;> simp [X.direct]
  mul_one X := by ext1 <;> simp [X.direct]
  mul_assoc X Y Z := by
    ext1
    · simp [mul_assoc]
    simp only [mul_l,mul_A]
    linear_combination err_assoc X.direct Y.direct Z.direct

theorem bound (X Y : Lift) : |(X*Y).l.im-X.l.im-Y.l.im| < π/2 := by
  rw [mul_l,add_im,add_im]
  convert err_lt X.direct Y.direct using 2
  ring

end Lift

structure Loop where
  toFun : ℝ → Lift
  ca : Continuous (fun x => (toFun x).A)
  cl : Continuous (fun x => (toFun x).l)
  per : Function.Periodic toFun 1

instance : CoeFun Loop (fun _ => ℝ → Lift) := ⟨Loop.toFun⟩

end CriticalAMO.RealWinding
