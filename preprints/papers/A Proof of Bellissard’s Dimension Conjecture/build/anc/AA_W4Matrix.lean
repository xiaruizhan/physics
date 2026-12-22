module

public import AA_W3Degree
public import AA_WindingParam
public import AA_AntiDecayChart

/-! # The physical real cocycle and its complex-linear part (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Chart
open Matrix Complex ConePositive RealUpper GaussianEnd
open Tangent (Mat)
open Monodromy (Point)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

def matrix (p : Point) (x : ℝ) := realTransfer p.e p.s p.k x

theorem matrix_direct (p : Point) (x : ℝ) : Direct (matrix p x) := by
  have hr := RealUpper.real p.phase_unit p.surface x
  rw [Complex.conj_ofReal] at hr
  apply direct_of_det_one
  · exact fun i j => congrArg (fun A : Mat => A i j) hr
  have he := congrArg Matrix.det (base_transfer p.e p.s p.k x)
  rw [det_mul,det_mul,show (raw p.e p.s p.k x).det = 1 from p.sl x,one_mul] at he
  exact mul_left_cancel₀ (base_unit _).ne_zero (he.trans (mul_one _).symm)

def physical (E u k X Y : ℝ) : Mat :=
  !![E*(r k+1)/(2*r k)-(r k+1)*X,r k*u+k*Y;
    -r k*u+k*Y,E*(r k-1)/(2*r k)+(r k-1)*X]

theorem physical_lin (E u k X Y : ℝ) :
    lin (physical E u k X Y) = E/2 - I*r k*u - X := by
  have hn : (r k:ℂ) ≠ 0 := by exact_mod_cast (r_pos k).ne'
  simp [physical,lin]
  field_simp
  ring

set_option maxHeartbeats 1500000 in
theorem physical_eq {e k : ℝ} {s ξ : ℂ} (hs : ‖s‖ = 1) (he : Surface e s k)
    (hξ : conj ξ = ξ⁻¹) :
    LaurentEnd.transfer e s (I*k) ξ * base k =
      base k * physical e s.re k ξ.re ξ.im := by
  have hn : (r k:ℂ) ≠ 0 := by exact_mod_cast (r_pos k).ne'
  have ht : (r k:ℂ)^2 = 1 + (k:ℂ)^2 := by simp [r_sq,mul_pow]
  have hw : (k:ℂ)*e + 2*(r k:ℂ)^2*s.im = 0 := by
    rw [ht]
    exact_mod_cast (show k*e + 2*(1+k^2)*s.im = 0 by linarith [AntiDecay.surface_im hs he])
  have hξ' : ξ⁻¹ = ξ.re - ξ.im*I := by rw [← hξ]; apply Complex.ext <;> simp
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [base,physical,LaurentEnd.transfer,ConePairing.laurent,Tangent.c0,Tangent.p0,Tangent.q0,
      Matrix.mul_apply,Fin.sum_univ_two,hξ']
  all_goals rw [← Complex.re_add_im s,← Complex.re_add_im ξ]
  all_goals simp only [Complex.add_re, Complex.add_im, ofReal_re, ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im,zero_add,neg_zero,add_zero]
  all_goals apply mul_left_cancel₀ (show (2:ℂ)*r k ≠ 0 from mul_ne_zero two_ne_zero hn)
  · linear_combination (norm := (field_simp; ring_nf; simp [Complex.I_sq,Complex.I_pow_three]))
      (k:ℂ) * hw + ((e:ℂ)+2*r k*ξ.re) * ht
  · linear_combination (norm := (field_simp; ring_nf; simp [Complex.I_sq,Complex.I_pow_three]; ring))
      I*((r k:ℂ)+1) * hw - 2*(r k:ℂ)*((s.re:ℂ)+s.im*I) * ht
  · linear_combination (norm := (field_simp; ring_nf; simp [Complex.I_sq,Complex.I_pow_three]))
      -(I*((r k:ℂ)+1)) * hw + 2*(r k:ℂ)*((s.re:ℂ)+s.im*I) * ht
  · linear_combination (norm := (field_simp; ring_nf; simp [Complex.I_sq,Complex.I_pow_three]))
      -(k:ℂ) * hw - ((e:ℂ)+2*r k*ξ.re) * ht

theorem matrix_eq (p : Point) (x : ℝ) :
    matrix p x = physical p.e p.s.re p.k (phase x).re (phase x).im := by
  have hp : conj (phase x) = (phase x)⁻¹ := by
    simpa only [conj_ofReal] using RealUpper.phase_conj x
  have hb := (base_transfer p.e p.s p.k x).trans (physical_eq p.phase_unit p.surface hp)
  have hc := congrArg (fun A : Mat => (base p.k)⁻¹ * A) hb
  simpa only [matrix,← mul_assoc,nonsing_inv_mul _ (base_unit _),one_mul] using hc

def center (p : Point) : ℂ := p.e/2 - I*r p.k*p.s.re

theorem lin_eq (p : Point) (x : ℝ) :
    lin (matrix p x) = center p - (phase x).re := by rw [matrix_eq,physical_lin,center]

theorem center_sq (p : Point) :
    ‖center p‖^2 = 1 + p.k^2 + (p.e/(2*r p.k))^2 := by
  have ht : (r p.k)^2 = 1+p.k^2 := Real.sq_sqrt (by positivity)
  have hu : p.s.re^2 + p.s.im^2 = 1 := by
    rw [sq,sq,← normSq_apply,← Complex.sq_norm,p.phase_unit,one_pow]
  have hv : (2*(r p.k)^2*p.s.im)^2 = (p.k*p.e)^2 := by
    rw [ht,AntiDecay.surface_im p.phase_unit p.surface,neg_sq]
  have hn := (r_pos p.k).ne'
  simp [center,Complex.sq_norm,normSq_apply,Complex.mul_re,Complex.mul_im]
  apply mul_left_cancel₀ (show 4*(r p.k)^2 ≠ 0 by positivity)
  linear_combination (norm := (field_simp;ring))
    (p.e^2+4*(r p.k)^2) * ht + 4*(r p.k)^4 * hu - hv

theorem center_bound (p : Point) : 1 ≤ ‖center p‖ := by
  apply (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp
  rw [center_sq]
  nlinarith [sq_nonneg p.k,sq_nonneg (p.e/(2*r p.k))]

theorem center_ne (p : Point) : center p ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le (center_bound p))

theorem quotient_pos (p : Point) (x : ℝ) : 0 < (lin (matrix p x) / center p).re := by
  let z := lin (matrix p x) / center p
  have hn : z ≠ 0 := div_ne_zero (matrix_direct p x).ne (center_ne p)
  have ha : ‖z-1‖ ≤ 1 := by
    unfold z
    rw [lin_eq,sub_div,div_self (center_ne _),sub_right_comm,sub_self,
      zero_sub,norm_neg,norm_div,div_le_one (norm_pos_iff.mpr (center_ne _)),norm_real,
      Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [Recip.phase_turn,norm_pow,Recip.turn_unit,one_pow]
    exact center_bound p
  have hb := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr ha
  have hc := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [Complex.sq_norm,normSq_apply] at hc
  rw [Complex.sq_norm,normSq_apply,sub_re,sub_im,one_re,one_im] at hb
  change 0 < z.re
  linarith

theorem zero_real (p : Point) (he : p.e = 0) (hs : p.s ≠ -1) : p.s = 1 := by
  have h := p.surface
  have hR : 1-(I*(p.k:ℂ))^2 ≠ 0 := by
    rw [← r_sq]
    exact pow_ne_zero _ (by exact_mod_cast (r_pos p.k).ne')
  rw [Surface,he,ofReal_zero,zero_mul,zero_mul,zero_add,mul_eq_zero] at h
  have hh := sub_eq_zero.mp (h.resolve_left hR)
  exact (sq_eq_one_iff.mp hh).resolve_right hs

theorem center_slit (p : Point) (hs : p.s ≠ -1) : I*center p ∈ slitPlane := by
  rw [mem_slitPlane_iff,center]
  by_cases he : p.e = 0
  · left
    simp [he,zero_real p he hs,r_pos]
  · right
    simp [mul_im,mul_re,he]

end CriticalAMO.RealWinding.Chart
