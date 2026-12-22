module

public import AA_WronskianSmooth

/-! # Replacing the energy in the mixed response -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge
open Tangent (Jet Mat c0 p0 q0 paramJet gauge)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k f b u R : ℝ} {H : Mat}

theorem trace_product (A B : Mat) : ‖(A*B).trace‖ ≤ 4*‖A‖*‖B‖ := by
  have hh (i j : Fin 2) : ‖A i j * B j i‖ ≤ ‖A‖*‖B‖ := by
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_apply_le_norm A) (Matrix.norm_apply_le_norm B)
      (norm_nonneg _) (norm_nonneg _)
  simp only [trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    (hh 0 0) (hh 0 1))) ((norm_add_le _ _).trans (add_le_add (hh 1 0) (hh 1 1)))).trans_eq (by ring))

theorem beta_le (he : |e| ≤ 8) (hk : |k| ≤ 1/8) :
    ‖Response.beta e (Energy.phase 1 e k) k‖ ≤ 12 := by
  have hs : ‖Energy.phase 1 e k‖ = 1 :=
    (Energy.surface (ε:=1) (by simp) (Energy.box_regular he hk).le).1
  have ht : ‖I*(k:ℂ)‖ ≤ 1 := by simpa using (hk.trans (by norm_num : (1:ℝ)/8 ≤ 1))
  have hh : ‖1-(I*(k:ℂ))^2‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one,norm_pow]
    nlinarith [norm_nonneg (I*(k:ℂ))]
  rw [Response.beta,norm_neg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul (2 * Energy.phase 1 e k),norm_mul (2:ℂ),Complex.norm_ofNat,hs,
    Complex.norm_real,Real.norm_eq_abs]
  linarith only [mul_le_mul he ht (norm_nonneg _) (by norm_num),hh]

namespace Cycle
variable (c : Cycle S h e (Energy.phase 1 e k) k) (d : Cycle S h f (Energy.phase 1 f k) k)

theorem replace (hR : 0 ≤ R) (hc : c.jet = compete e k b H)
    (hl : ∀ a : Circle, ‖responseMatrix e k b H a - responseMatrix f k b H a‖ ≤ R*|e-f|) :
    ‖c.mixed d - d.L (compete f k b H)‖ ≤ 4*R*|e-f| := by
  rw [mixed,hc,L,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, ‖d.A i‖ * (4*R*|e-f|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← trace_sub,← mul_sub]
      exact (trace_product (d.A i) _).trans
        ((mul_le_mul_of_nonneg_left (hl (d.a i)) (by positivity : 0 ≤ 4*‖d.A i‖)).trans_eq
          (by ring))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right d.A_mass (by positivity)).trans_eq (one_mul _)

theorem scaled_response (hr : Energy.r f k ^ 2 < 1)
    (hd : d.Responds ((Energy.chart 1).velocity f k u)) (b : ℝ) (H : Mat) :
    Response.beta f (Energy.phase 1 f k) k * d.L (compete f k b H) =
      coeff k * ((b:ℂ)-u) * r k := by
  have hs : Surface f (Energy.phase 1 f k) k := (Energy.surface (ε:=1) (by simp) hr.le).2
  have hh (v : ℝ) := congrArg d.L (Energy.scaled (ε:=1) (by simp) hr v)
  simp only [d.L_smul,d.L_sub,hd.2] at hh
  have hu := hh u
  rw [hd.1] at hu
  rw [compete,d.L_add,d.L_smul,d.L_gauge hs,add_zero]
  linear_combination coeff k * (hh b - hu)

theorem slope_le (hf : |f| ≤ 8) (hk : |k| ≤ 1/8)
    (hd : d.Responds ((Energy.chart 1).velocity f k u)) (b : ℝ) (H : Mat) :
    |b-u| ≤ 24 * ‖d.L (compete f k b H)‖ := by
  have hh := congrArg norm (d.scaled_response (Energy.box_regular hf hk) hd b H)
  simp only [coeff, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, one_mul,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_of_pos (r_pos k)] at hh
  have hr : r k ^ 2 = 1+k^2 := Real.sq_sqrt (by positivity)
  have ht : 1 ≤ r k ^ 2 := hr.symm ▸ le_add_of_nonneg_right (sq_nonneg k)
  linarith only [hh,mul_le_mul_of_nonneg_right (beta_le hf hk) (norm_nonneg (d.L (compete f k b H))),
    mul_le_mul_of_nonneg_right ht (abs_nonneg (b-u))]

end Cycle
end CriticalAMO.Wronskian
