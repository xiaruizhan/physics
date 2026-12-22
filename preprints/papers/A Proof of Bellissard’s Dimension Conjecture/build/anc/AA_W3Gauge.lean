module

public import AA_ChartTransition
public import AA_WindingDegree

/-! # Explicit reciprocal gauge in signed real coordinates (W3) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Recip
open Matrix Complex ConePositive RealUpper
open Tangent (Mat)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

variable {k h : ℝ} {H s p τ u : ℂ}

def d (k : ℝ) := r k + 1

def wire (k : ℝ) (p : ℂ) : Mat :=
  !![0, p; -(|k|:ℝ) * conj p, I*k*(p-conj p / (|k|:ℝ))]

def gauge (k : ℝ) (p : ℂ) : Mat :=
  !![-k * p.im / (d (-k⁻¹):ℂ), d k * p.re / (d (-k⁻¹):ℂ);
     -((k:ℂ)^2) * p.re, -(k:ℂ) * d k * p.im]

theorem d_pos (k : ℝ) : 0 < d k := by unfold d; have := r_pos k; positivity

theorem gauge_real (k : ℝ) (p : ℂ) : IsReal (gauge k p) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gauge]

theorem gauge_det (_hk : k ≠ 0) (hp : ‖p‖ = 1) :
    (gauge k p).det = ((k^2 * d k / d (-k⁻¹) : ℝ) : ℂ) := by
  have he : (p.re : ℂ)^2 + (p.im : ℂ)^2 = 1 := by
    exact_mod_cast (show p.re^2 + p.im^2 = 1 from by
      rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hp,one_pow])
  simp [gauge,det_fin_two]
  linear_combination ((k:ℂ)^2*d k / (d (-k⁻¹):ℂ)) * he

theorem gauge_direct (hk : k ≠ 0) (hp : ‖p‖ = 1) : Direct (gauge k p) := by
  refine ⟨gauge_real k p,?_⟩
  rw [gauge_det hk hp,ofReal_re]
  have := d_pos k
  have := d_pos (-k⁻¹)
  exact div_pos (mul_pos (sq_pos_of_ne_zero hk) (d_pos _)) (d_pos _)

theorem d_inv (hk : k ≠ 0) : d (-k⁻¹) = 1 + r k / |k| := by
  unfold d
  rw [add_comm]
  congr 1
  apply (sq_eq_sq₀ (r_pos _).le (div_nonneg (r_pos _).le (abs_nonneg _))).mp
  rw [div_pow,sq_abs,r,r,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem d_pair (hk : k ≠ 0) :
    (d (-k⁻¹):ℂ)*(|k|:ℝ) = (|k|:ℝ) + (r k:ℂ) ∧
    (d (-k⁻¹):ℂ)⁻¹ = (|k|:ℝ) * ((r k:ℂ) - (|k|:ℝ)) := by
  have hp := abs_pos.mpr hk
  have he : d (-k⁻¹)*|k| = |k| + r k := by rw [d_inv hk,add_mul,one_mul,div_mul_cancel₀ _ hp.ne']
  refine ⟨by exact_mod_cast he,?_⟩
  have hw : (d (-k⁻¹))⁻¹ = |k| * (r k - |k|) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc,he,add_comm,← sq_sub_sq,sq_abs,r,Real.sq_sqrt (by positivity)]
    ring
  exact_mod_cast hw

set_option maxHeartbeats 1000000 in
theorem gauge_eq (hk : k ≠ 0) (p : ℂ) :
    base (-k⁻¹) * gauge k p = wire k p * base k := by
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have hdn : (d (-k⁻¹):ℂ) ≠ 0 := by exact_mod_cast (d_pos _).ne'
  have han : (↑|k|:ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hk).ne'
  have hk2 : (↑|k|:ℂ)^2 = (k:ℂ)^2 := by exact_mod_cast sq_abs k
  have ht : (r k:ℂ)^2 = 1+(k:ℂ)^2 := by simp [r_sq,mul_pow]
  have hb (t : ℝ) : (r t:ℂ)+1 = d t := by simp [d]
  have hm : (d (-k⁻¹):ℂ) = (↑|k|+(r k:ℂ)) / (↑|k|:ℂ) := (eq_div_iff han).mpr (d_pair hk).1
  have hd : (d k:ℂ) = (r k:ℂ)+1 := (hb k).symm
  have pe := Complex.re_add_im p
  have pc : conj p = p.re - p.im * I := by apply Complex.ext <;> simp
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [base,gauge,wire,Matrix.mul_apply,Fin.sum_univ_two,hb]
  all_goals try rw [pc]
  all_goals rw [← pe]
  all_goals simp only [Complex.add_re, Complex.add_im, ofReal_re, ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im,zero_add,neg_zero,add_zero]
  · rw [mul_div_cancel₀ _ hdn]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  · rw [mul_div_cancel₀ _ hdn]
    field_simp
  all_goals simp only [div_eq_mul_inv,(d_pair hk).2]
  all_goals rw [hm,hd]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp only [Complex.I_sq,Complex.I_pow_three,← hk2, ht]; ring

open ChartTransition Tangent
open CriticalAMO.Frame (transfer)

def Z : Mat := !![1,0;0,-1]

theorem transfer_neg (e s t ξ : ℂ) :
    transfer e s t ξ * Z = Z * transfer e (-s) (-t) ξ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer,c0,p0,q0,Z,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem choose_phase (hk : k ≠ 0) (hs : ‖s‖ = 1) (hH : ‖H‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u*(I*k)*s/H^2 = (|k|:ℝ) * conj u := by
  let a := (↑|k|:ℂ) * H^2 / (I*k*s)
  have ha : ‖a‖ = 1 := by simp [a,hs,hH,hk]
  have han : a ≠ 0 := norm_ne_zero_iff.mp (ha.trans_ne one_ne_zero)
  let u := exp (log a / 2)
  have hu : u^2 = a := by
    rw [sq,← exp_add,add_halves,Complex.exp_log han]
  have hn : ‖u‖ = 1 := by
    rw [← hu,norm_pow] at ha
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (ha.trans (one_pow 2).symm)
  have hsn := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  have hHn := norm_ne_zero_iff.mp (hH.trans_ne one_ne_zero)
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  refine ⟨u,hn,?_⟩
  rw [ChartTransition.conj_unit hn]
  apply mul_left_cancel₀ (show u ≠ 0 from exp_ne_zero _)
  rw [← mul_div_assoc,← mul_assoc,← mul_assoc,← sq,hu,mul_left_comm u,mul_inv_cancel₀
    (show u ≠ 0 from exp_ne_zero _),mul_one]
  unfold a
  field_simp


theorem wire_eq (hk : k ≠ 0) (hτ : ‖τ‖ = 1)
    (hu : u*(I*k)*s/H^2 = (|k|:ℝ) * conj u) :
    wire k (u*τ⁻¹) = u • (Z * (D H s (I*k) τ)ᵀ) := by
  have hk2 : (↑|k|:ℂ)^2 = (k:ℂ)^2 := by exact_mod_cast sq_abs k
  have han : (↑|k|:ℂ) ≠ 0 := by exact_mod_cast (abs_pos.mpr hk).ne'
  have hv : u*s/H^2 = -(I*k)*(conj u)/(↑|k|:ℂ) := by
    rw [eq_div_iff han]
    apply mul_left_cancel₀ han
    calc
      _ = ((↑|k|:ℂ)^2) * (u*s/H^2) := by ring
      _ = -(I*k) * (u*(I*k)*s/H^2) := by
        rw [hk2]
        linear_combination (k:ℂ)^2 * (u*s/H^2) * Complex.I_sq
      _ = _ := by rw [hu]; ring
  rw [D_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two,Matrix.transpose_apply] <;>
    simp [wire,Z,ChartTransition.conj_unit hτ]
  · linear_combination -τ * hu
  · linear_combination -τ * hv

theorem wire_transfer {e : ℝ} (hk : k ≠ 0) (hH : ‖H‖ = 1) (hs : ‖s‖ = 1)
    (hτ : ‖τ‖ = 1) (he : Surface e s k)
    (hu : u*(I*k)*s/H^2 = (|k|:ℝ) * conj u) :
    transfer (nextE H s (I*k)) (H/s) (I*(-(k:ℂ)⁻¹)) (τ^2/H) * wire k (u*τ⁻¹) =
      wire k (u*(H*τ)⁻¹) * transfer e s (I*k) (τ^2) := by
  have hkn : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have ht := intertwine (norm_ne_zero_iff.mp (hH.trans_ne one_ne_zero))
    (norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)) (mul_ne_zero I_ne_zero hkn)
    (norm_ne_zero_iff.mp (hτ.trans_ne one_ne_zero)) he
  have ha := congrArg Matrix.transpose ht.symm
  rw [transpose_mul,transpose_mul,transpose_transpose,transpose_transpose] at ha
  have hj : -(I*(-(k:ℂ)⁻¹)) = nextT (I*k) := by
    simp [nextT,_root_.mul_inv_rev,mul_comm]
  have hv : -(H/s) = nextS H s := by simp [nextS,neg_div]
  rw [wire_eq hk hτ hu,wire_eq hk (by rw [norm_mul,hH,hτ,mul_one]) hu,mul_smul_comm,
    smul_mul_assoc,← mul_assoc,transfer_neg,hj,hv,mul_assoc,ha,mul_assoc]

def turn (x : ℝ) := exp (π*x*I)

@[simp] theorem turn_unit (x : ℝ) : ‖turn x‖ = 1 := by
  simp [turn,Complex.norm_exp]

theorem turn_ne (x : ℝ) : turn x ≠ 0 := exp_ne_zero _

theorem turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn,mul_add,add_mul,Complex.exp_add]

theorem turn_one (x : ℝ) : turn (x+1) = -turn x := by
  rw [turn_add,show turn 1 = -1 by simp [turn,Complex.exp_pi_mul_I]]
  simp

theorem phase_turn (x : ℝ) : GaussianEnd.phase x = turn x^2 := by
  rw [GaussianEnd.phase,turn,sq,← exp_add]
  congr 1
  ring

theorem shifted (x h : ℝ) : GaussianEnd.phase (↑(x + -(h/2)) : ℂ) = turn x^2/turn h := by
  rw [GaussianEnd.phase,turn,turn,sq,← exp_add,← exp_sub]
  push_cast
  congr 1
  ring

theorem gauge_transfer {e e' : ℝ} (hk : k ≠ 0) (hs : ‖s‖ = 1) (he : Surface e s k)
    (he' : (e':ℂ) = nextE (turn h) s (I*k))
    (hu : u*(I*k)*s/(turn h)^2 = (|k|:ℝ) * conj u) (x : ℝ) :
    realTransfer e' (turn h/s) (-k⁻¹) (↑(x + -(h/2)) : ℂ) * gauge k (u*(turn x)⁻¹) =
      gauge k (u*(turn (x+h))⁻¹) * realTransfer e s k x := by
  have ha := wire_transfer hk (turn_unit h) hs (turn_unit x) he hu
  have hb :
      raw e' (turn h/s) (-k⁻¹) (↑(x + -(h/2)) : ℂ) * wire k (u*(turn x)⁻¹) =
      wire k (u*(turn (x+h))⁻¹) * raw e s k x := by
    rw [raw,raw,shifted,phase_turn,he',Complex.ofReal_neg,Complex.ofReal_inv,turn_add,
      mul_comm (turn x) (turn h)]
    exact ha
  have hc : base (-k⁻¹) * (realTransfer e' (turn h/s) (-k⁻¹) (↑(x + -(h/2)) : ℂ) *
        gauge k (u*(turn x)⁻¹)) =
      base (-k⁻¹) * (gauge k (u*(turn (x+h))⁻¹) * realTransfer e s k x) := by
    rw [← mul_assoc,base_transfer,mul_assoc,gauge_eq hk,← mul_assoc,hb,
      ← mul_assoc (base _) (gauge _ _),gauge_eq hk,mul_assoc,mul_assoc,base_transfer]
  have hh := congrArg (fun A : Mat => (base (-k⁻¹))⁻¹ * A) hc
  simpa only [← mul_assoc,nonsing_inv_mul _ (base_unit _),one_mul] using hh

end CriticalAMO.RealWinding.Recip
