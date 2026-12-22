module

public import AA_WronskianJet
public import Mathlib.Analysis.Matrix.Normed

/-! # Two-column determinants and normalized periodic vectors -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle
open Tangent (Jet Mat c0 p0 q0)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k f : ℝ} {s t : ℂ}

def vnorm (x y : ℂ) : ℝ := Real.sqrt (‖x‖^2 + ‖y‖^2)
def col (M : Mat) (x y : ℂ) (i : Fin 2) := M i 0 * x + M i 1 * y

theorem vnorm_sq (x y : ℂ) : vnorm x y ^ 2 = ‖x‖^2 + ‖y‖^2 := Real.sq_sqrt (by positivity)

theorem vnorm_nonneg (x y : ℂ) : 0 ≤ vnorm x y := Real.sqrt_nonneg _

theorem vnorm_le (x y : ℂ) : ‖x‖ ≤ vnorm x y ∧ ‖y‖ ≤ vnorm x y := by
  have hp := vnorm_nonneg x y
  constructor <;> nlinarith [vnorm_sq x y,sq_nonneg ‖x‖,sq_nonneg ‖y‖]

theorem col_le (M : Mat) (x y : ℂ) (i : Fin 2) : ‖col M x y i‖ ≤ 2*‖M‖*vnorm x y := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul (Matrix.norm_apply_le_norm M (i:=i) (j:=0)) (vnorm_le x y).1
    (norm_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (Matrix.norm_apply_le_norm M (i:=i) (j:=1)) (vnorm_le x y).2
    (norm_nonneg _) (norm_nonneg _)
  linarith

theorem rank_le (x y : ℂ) : ‖rankJ x y‖ ≤ ‖x‖^2 + ‖y‖^2 := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rankJ,norm_pow] <;>
    nlinarith [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖]

theorem trace_rank (x y u v : ℂ) :
    (rankJ u v * rankJ x y).trace = -(x*v-y*u)^2 := by
  simp [rankJ,trace_fin_two]
  ring

namespace Cycle
variable (c : Cycle S h e s k) (d : Cycle S h f t k)

def size (i : ι) := vnorm (c.x i) (c.y i)

theorem size_pos (i : ι) : 0 ≤ c.size i := vnorm_nonneg _ _
theorem size_mass : ∑ i,c.size i ^ 2 = 1 := by simp only [size,vnorm_sq,c.mass]

theorem A_mass : ∑ i,‖c.A i‖ ≤ 1 :=
  (Finset.sum_le_sum (fun _ _ => rank_le _ _)).trans_eq c.mass

theorem U_bound : ‖c.U‖ ≤ 1 := by
  have hh := (norm_sum_le _ _).trans c.A_mass
  rw [U,norm_smul,norm_inv,Complex.norm_ofNat]
  linarith

theorem X_bound : ‖c.X‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [norm_smul,norm_inv,point,Circle.norm_coe,inv_one,one_mul] using c.A_mass

def W (i j : ι) := c.x i * d.y j - c.y i * d.x j

def WT (i j : ι) (M N : Mat) :=
  col M (c.x i) (c.y i) 0 * col N (d.x j) (d.y j) 1 -
  col M (c.x i) (c.y i) 1 * col N (d.x j) (d.y j) 0

theorem W_le (i j : ι) : ‖c.W d i j‖ ≤ c.size i * d.size j := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  apply le_of_sq_le_sq _ (mul_nonneg (c.size_pos i) (d.size_pos j))
  rw [mul_pow,size,size,vnorm_sq,vnorm_sq]
  nlinarith [sq_nonneg (‖c.x i‖*‖d.x j‖-‖c.y i‖*‖d.y j‖)]

theorem WT_le (i j : ι) (M N : Mat) :
    ‖c.WT d i j M N‖ ≤ 8*‖M‖*‖N‖*(c.size i*d.size j) := by
  have hu := c.size_pos i
  have hb (a b : Fin 2) := mul_le_mul (col_le M (c.x i) (c.y i) a)
    (col_le N (d.x j) (d.y j) b) (norm_nonneg _) (by unfold size at hu; positivity)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,size,size]
  linarith only [hb 0 1,hb 1 0]

theorem WT_diff (i j : ι) (M N P : Mat) :
    ‖c.WT d i j M N - c.WT d i j M P‖ ≤ 8*‖M‖*‖N-P‖*(c.size i*d.size j) := by
  convert c.WT_le d i j M (N-P) using 2
  simp [WT,col]
  ring

theorem WT_diag (i j : ι) {M : Mat} (hm : M.det = 1) :
    c.WT d i j M M = c.W d i j := by
  rw [Matrix.det_fin_two] at hm
  unfold W WT col
  linear_combination (c.x i*d.y j-c.y i*d.x j)*hm

theorem WT_step (i j : ι) :
    c.WT d i j (F e s k (c.a i)) (F f t k (d.a j)) ^2 = c.W d (S i) (S j) ^2 := by
  obtain ⟨u,hu,hx,hy⟩ := c.step i
  obtain ⟨v,hv,ha,hb⟩ := d.step j
  simp only [WT,col,W,hx,hy,ha,hb]
  linear_combination (c.x (S i)*d.y (S j)-c.y (S i)*d.x (S j))^2*(v^2*hu+hv)

end Cycle
end CriticalAMO.Wronskian
