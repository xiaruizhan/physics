module

public import AA_W4Loop

/-! # A fixed real cone at large energy and the exact lifted plateau -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Chart
open Matrix Complex ConePositive
open Tangent (Mat)
open Monodromy (Point)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

def H : Mat := !![1,1;1,-1]

theorem H_real : IsReal H := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [H]

theorem H_sq : H * H = (2:ℂ) • (1:Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [H,Matrix.mul_apply,Fin.sum_univ_two]

def Bright (A : Mat) := ∀ i j, 0 < ((H*A*H) i j).re

variable {A B : Mat} {p : Point}

theorem Bright.mul (ha : Bright A) (hb : Bright B) (hr : IsReal A) : Bright (A*B) := by
  intro i j
  have hr' := (H_real.mul hr).mul H_real
  have ht : 0 < (((H*A*H)*(H*B*H)) i j).re := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp only [add_re,mul_re,hr'.im,zero_mul,sub_zero]
    exact add_pos (mul_pos (ha _ _) (hb _ _)) (mul_pos (ha _ _) (hb _ _))
  have he : (H*A*H)*(H*B*H) = (2:ℂ) • (H*(A*B)*H) := by
    rw [← mul_assoc,← mul_assoc,mul_assoc (H*A) H,H_sq,mul_smul_comm,mul_one,
      smul_mul_assoc,smul_mul_assoc,mul_assoc H A]
  rw [he,Matrix.smul_apply,smul_eq_mul,mul_re,re_ofNat,im_ofNat,zero_mul,sub_zero] at ht
  linarith

theorem Bright.lin_pos (ha : Bright A) (hr : IsReal A) : 0 < (lin A).re := by
  have hp := add_pos (ha 0 0) (ha 1 1)
  simp only [Matrix.mul_apply,Fin.sum_univ_two] at hp
  simp [H] at hp
  simp [lin,hr.im]
  linarith

theorem select (X : Lift) (ht : |X.l.im| < 3*π/2) (hc : 0 < (lin X.A).re) :
    |X.l.im| < π/2 := by
  rw [← X.exp_l,Complex.exp_re] at hc
  have hb := pos_of_mul_pos_right hc (Real.exp_pos _).le
  by_contra! hn
  have h := Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)
  rw [Real.cos_abs] at h
  exact hb.not_ge h

theorem hadamard (e k u X Y : ℝ) :
    H * physical e u k X Y * H =
      !![(e:ℂ)-2*X+2*k*Y, e/(r k:ℂ)-2*r k*X-2*r k*u;
          e/(r k:ℂ)-2*r k*X+2*r k*u, (e:ℂ)-2*X-2*k*Y] := by
  have hn : (r k:ℂ) ≠ 0 := by exact_mod_cast (r_pos _).ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [H,physical,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp <;> ring

theorem physical_bright {e k u X Y : ℝ} (hk : |k| ≤ 1) (hu : |u| ≤ 1)
    (hX : |X| ≤ 1) (hY : |Y| ≤ 1) (he : 8 < e) : Bright (physical e u k X Y) := by
  have hr := r_pos k
  have h1 : |k*Y| ≤ 1 := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hk).trans hY
  have h2 : 4*r k < e / r k := by
    rw [lt_div_iff₀ hr,mul_assoc,← sq,r,Real.sq_sqrt (by positivity)]
    nlinarith [sq_abs k,abs_nonneg k]
  have h3 : |r k*X| ≤ r k := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hX
  have h4 : |r k*u| ≤ r k := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le hu
  intro i j
  rw [hadamard]
  fin_cases i <;> fin_cases j <;>
    simp [mul_re,mul_im] <;>
    linarith [abs_le.mp hX,abs_le.mp h1,abs_le.mp h3,abs_le.mp h4]

theorem matrix_bright (hk : |p.k| ≤ 1) (he : 8 < p.e) (x : ℝ) : Bright (matrix p x) := by
  have ht : ‖GaussianEnd.phase x‖ = 1 := by
    rw [Recip.phase_turn,norm_pow,Recip.turn_unit,one_pow]
  rw [matrix_eq]
  exact physical_bright hk ((abs_re_le_norm _).trans p.phase_unit.le)
    ((abs_re_le_norm _).trans ht.le) ((abs_im_le_norm _).trans ht.le) he

theorem first_angle (hk : |p.k| ≤ 1) (he : 8 < p.e) (x : ℝ) :
    |(loop p x).l.im| < π/2 := by
  apply select _ _ ((matrix_bright hk he x).lin_pos (matrix_direct p x).real)
  have hc : 0 ≤ (I*center p).im := by simp [center]; linarith
  have hh := arg_nonneg_iff.mpr hc
  have hv := arg_le_pi (I*center p)
  have hu := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (quotient_pos p x)))
  rw [loop_l,angle_im]
  exact abs_lt.mpr (by constructor <;> linarith [Real.pi_pos])

theorem iter_bright (hk : |p.k| ≤ 1) (he : 8 < p.e) (h x : ℝ) (n : ℕ) :
    Bright ((loop p).iter h (n+1) x).A := by
  induction n with
  | zero => simpa [Loop.iter_succ] using matrix_bright hk he x
  | succ n ih =>
    rw [Loop.iter_succ,Lift.mul_A,loop_A]
    exact (matrix_bright hk he _).mul ih (matrix_direct _ _).real

theorem iter_angle (hk : |p.k| ≤ 1) (he : 8 < p.e) (h x : ℝ) (n : ℕ) :
    |(loop p).theta h n x| < π/2 := by
  unfold Loop.theta
  induction n with
  | zero => simp [Real.pi_pos]
  | succ n ih =>
    apply select _ _ ((iter_bright hk he h x n).lin_pos (Lift.direct _).real)
    rw [Loop.iter_succ]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (Lift.bound (loop p (x+n*h)) ((loop p).iter h n x))
    obtain ⟨h₃,h₄⟩ := abs_lt.mp ih
    obtain ⟨h₅,h₆⟩ := abs_lt.mp (first_angle hk he (x+n*h))
    exact abs_lt.mpr (by constructor <;> linarith)

theorem large_label (hk : |p.k| ≤ 1) (he : 8 < p.e) (h : ℝ) : label h p = 0 := by
  have hu : (loop p).U h = 0 := by
    apply linear_zero (C:=π)
    intro n
    have ht : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖(loop p).theta h n x‖ ≤ π/2 := by
      intro x _
      rw [Real.norm_eq_abs]
      exact (iter_angle hk he h x n).le
    have hv : |(loop p).avg h n| ≤ π/2 := by
      simpa [Loop.avg] using intervalIntegral.norm_integral_le_of_norm_le_const ht
    have hl := abs_le.mp ((loop p).approx h n)
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hv])
  simp [label,hu]

end CriticalAMO.RealWinding.Chart
