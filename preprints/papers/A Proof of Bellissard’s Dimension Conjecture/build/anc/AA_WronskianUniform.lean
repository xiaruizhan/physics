module

public import AA_WronskianJet
public import Mathlib.Analysis.Matrix.Normed

/-! # Uniform transfer and basis bounds on the small-height chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix RotationJet
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {e f k : ℝ} {s : ℂ}

private theorem r_half (he : |e| ≤ 8) (hk : |k| ≤ 1/8) : |Energy.r e k| ≤ 1/2 := by
  rw [Energy.r,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*(1+k^2)),
    div_le_iff₀ (by positivity)]
  linarith [mul_le_mul he hk (abs_nonneg _) (by norm_num),sq_nonneg k]

private theorem phase_norm (he : |e| ≤ 8) (hk : |k| ≤ 1/8) :
    ‖Energy.phase 1 e k‖ = 1 := by
  refine (Energy.surface (ε:=1) (by simp) (x:=e) (k:=k) ?_).1
  nlinarith [r_half he hk,sq_abs (Energy.r e k),abs_nonneg (Energy.r e k)]

private theorem sqrt_lip {x y : ℝ} (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    |Real.sqrt (1-x^2)-Real.sqrt (1-y^2)| ≤ |x-y| := by
  have h : ∀ a : ℝ, |a| ≤ 1/2 → 0 ≤ 1-a^2 ∧ 1/2 ≤ Real.sqrt (1-a^2) := by
    intro a ha
    have hl : 1/4 ≤ 1-a^2 := by nlinarith [sq_abs a,abs_nonneg a]
    exact ⟨by linarith,Real.le_sqrt_of_sq_le (by linarith)⟩
  have ha := h x hx
  have hb := h y hy
  have hs : |x+y| ≤ 1 := (abs_add_le _ _).trans (by linarith)
  have ht : 1 ≤ |Real.sqrt (1-x^2)+Real.sqrt (1-y^2)| := by
    exact le_trans (by linarith [ha.2,hb.2]) (le_abs_self _)
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) ht)
  rw [← abs_mul,mul_comm,← sq_sub_sq,Real.sq_sqrt ha.1,Real.sq_sqrt hb.1,
    show 1-x^2-(1-y^2) = -((x-y)*(x+y)) by ring,abs_neg,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hs

private theorem phase_lip (he : |e| ≤ 8) (hf : |f| ≤ 8) (hk : |k| ≤ 1/8) :
    ‖Energy.phase 1 f k - Energy.phase 1 e k‖ ≤ 2*|e-f| := by
  have hr : |Energy.r f k - Energy.r e k| ≤ |e-f| := by
    rw [Energy.r,Energy.r,← sub_div,show -(f*k)- -(e*k) = (e-f)*k by ring,
      abs_div,abs_mul,abs_of_pos (by positivity : 0 < 2*(1+k^2)),div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg k]) (abs_nonneg _)
  simp only [Energy.phase,one_mul,add_sub_add_comm,← sub_mul,← Complex.ofReal_sub]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [sqrt_lip (r_half hf hk) (r_half he hk)]

private theorem coeffs (he : |e| ≤ 8) (hs : ‖s‖ = 1) (hk : |k| ≤ 1/8) :
    ‖c0 e s (I*k)‖ ≤ 9 ∧ ‖p0 (I*k)‖ ≤ 1 ∧ ‖q0 (I*k)‖ ≤ 1 := by
  have ht : ‖s*(I*k)‖ ≤ 1 := by simp [hs]; linarith
  have hu : ‖(e:ℂ)-s*(I*k)‖ ≤ 9 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real,Real.norm_eq_abs]; linarith)
  have hk' : |k| ≤ 1 := by linarith
  refine ⟨(Matrix.norm_le_iff (by norm_num)).mpr ?_,(Matrix.norm_le_iff zero_le_one).mpr ?_,
    (Matrix.norm_le_iff zero_le_one).mpr ?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;> simp [c0,p0,q0,hs,hu,hk']
  linarith

theorem F_bound : ∃ C : ℝ, 0 < C ∧ ∀ {e f k : ℝ}, |e| ≤ 8 → |f| ≤ 8 → |k| ≤ 1/8 →
    ∀ (a b : Circle), ‖F e (Energy.phase 1 e k) k a‖ ≤ C ∧
      ‖F e (Energy.phase 1 e k) k a - F e (Energy.phase 1 e k) k b‖ ≤ C*‖(a:ℂ)-(b:ℂ)‖ ∧
      ‖F f (Energy.phase 1 f k) k b - F e (Energy.phase 1 e k) k b‖ ≤ C*|e-f| := by
  refine ⟨11,by norm_num,?_⟩
  intro e f k he hf hk a b
  obtain ⟨hc,hp,hq⟩ := coeffs he (phase_norm he hk) hk
  simp only [F,ConePairing.laurent,z]
  refine ⟨?_,?_,?_⟩
  · apply (norm_sub_le _ _).trans
    apply le_trans (add_le_add_left (norm_sub_le _ _) _)
    rw [norm_smul,norm_smul,norm_inv,Circle.norm_coe,inv_one,one_mul,one_mul]
    linarith
  · have hi : ‖(b:ℂ)⁻¹-(a:ℂ)⁻¹‖ = ‖(a:ℂ)-(b:ℂ)‖ := by
      rw [inv_sub_inv (Circle.coe_ne_zero b) (Circle.coe_ne_zero a),norm_div,norm_mul,
        Circle.norm_coe,Circle.norm_coe,one_mul,div_one]
    rw [sub_sub_sub_comm,sub_sub_sub_cancel_left,← sub_smul,← sub_smul]
    apply (norm_sub_le _ _).trans
    rw [norm_smul,norm_smul,norm_sub_rev (a:ℂ)⁻¹ (b:ℂ)⁻¹,hi,norm_sub_rev (b:ℂ) (a:ℂ)]
    linarith [mul_le_of_le_one_right (norm_nonneg ((a:ℂ)-(b:ℂ))) hp,
      mul_le_of_le_one_right (norm_nonneg ((a:ℂ)-(b:ℂ))) hq,norm_nonneg ((a:ℂ)-(b:ℂ))]
  · have ha := phase_lip he hf hk
    have ht : ‖(Energy.phase 1 f k - Energy.phase 1 e k) * (I*k)‖ ≤ 2*|e-f| := by
      rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (norm_nonneg _) (by linarith : |k| ≤ 1)).trans ha
    have hu : ‖(f:ℂ)-e - (Energy.phase 1 f k - Energy.phase 1 e k) * (I*k)‖ ≤ 11*|e-f| := by
      apply (norm_sub_le _ _).trans
      rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm f e]
      linarith [abs_nonneg (e-f)]
    rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,Matrix.norm_le_iff (by positivity)]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c0]
    · rw [sub_sub_sub_comm,← sub_mul]; exact hu
    · linarith [abs_nonneg (e-f)]
    · rw [add_comm,← sub_eq_add_neg,norm_sub_rev]; linarith [abs_nonneg (e-f)]
    · rw [← sub_mul]; linarith [abs_nonneg (e-f)]

private theorem prod_bound {A B : Mat} {a b : ℝ} (ha : ‖A‖ ≤ a) (hb : ‖B‖ ≤ b) :
    ‖A*B‖ ≤ 2*a*b := by
  have ha' := (norm_nonneg _).trans ha
  have hb' := (norm_nonneg _).trans hb
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.mul_apply,Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,two_mul,add_mul]
  exact add_le_add
    (mul_le_mul ((Matrix.norm_apply_le_norm _).trans ha)
      ((Matrix.norm_apply_le_norm _).trans hb) (norm_nonneg _) ha')
    (mul_le_mul ((Matrix.norm_apply_le_norm _).trans ha)
      ((Matrix.norm_apply_le_norm _).trans hb) (norm_nonneg _) ha')

private theorem middle_bound {U X C Q : Mat} {η : ℂ}
    (hu : ‖U‖ ≤ 1) (hx : ‖X‖ ≤ 1) (hc : ‖C‖ ≤ 9) (hq : ‖Q‖ ≤ 1)
    (hη : ‖η‖ = 1) : ‖Deformation.middle C Q U X η‖ ≤ 40 := by
  unfold Deformation.middle Tangent.comm
  apply (norm_add_le _ _).trans
  apply le_trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
  rw [norm_smul,hη,one_mul]
  linarith [prod_bound hu hc,prod_bound hc hu,prod_bound hq hx,prod_bound hx hq]

theorem basis_bound : ∃ C : ℝ, 0 < C ∧ ∀ {e k : ℝ} {U X : Mat} {η : ℂ},
    |e| ≤ 8 → |k| ≤ 1/8 → ‖U‖ ≤ 1 → ‖X‖ ≤ 1 → ‖η‖ = 1 →
      ‖basis e (Energy.phase 1 e k) (I*k) U X η‖ ≤ C := by
  refine ⟨50,by norm_num,?_⟩
  intro e k U X η he hk hu hx hη
  let s := Energy.phase 1 e k
  have hs : ‖s‖ = 1 := phase_norm he hk
  obtain ⟨hc,-,hq⟩ := coeffs he hs hk
  let M := Deformation.middle (c0 e s (I*k)) (q0 (I*k)) U X η
  have hm : ‖M‖ ≤ 40 := middle_bound hu hx hc hq hη
  have ha : ‖M 0 1 + M 1 0‖ ≤ 80 := (norm_add_le _ _).trans (by
    linarith [Matrix.norm_apply_le_norm M (i:=0) (j:=1),Matrix.norm_apply_le_norm M (i:=1) (j:=0)])
  have hu₁ := (Matrix.norm_apply_le_norm U (i:=0) (j:=1)).trans hu
  have hu₂ := (Matrix.norm_apply_le_norm U (i:=1) (j:=0)).trans hu
  have hb : ‖U 0 1 + U 1 0‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have ht : ‖(e:ℂ)-2*s*(I*k)‖ ≤ 10 := (norm_sub_le _ _).trans (by
    simp [hs]; linarith)
  have hw : ‖(M 0 1 + M 1 0 - (e-2*s*(I*k))*(U 0 1 + U 1 0))/(2*s)‖ ≤ 50 := by
    rw [norm_div,norm_mul (2:ℂ) s,hs,Complex.norm_ofNat,mul_one,
      div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith [mul_le_mul ht hb (norm_nonneg _) (by norm_num)]
  rw [Matrix.norm_le_iff (by norm_num)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [basis]
  · simpa [M,s] using hw
  · linarith
  · linarith

end CriticalAMO.Wronskian
