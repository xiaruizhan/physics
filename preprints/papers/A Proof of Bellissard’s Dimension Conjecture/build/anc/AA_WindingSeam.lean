module

public import AA_WindingParam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # W2 on the seams of the finite signed rectangle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet
open scoped ComplexConjugate

variable {h x y : ℝ} {p : P}

theorem coupling_neg (y : ℝ) : coupling (-y) = -coupling y := by
  rw [coupling,coupling,mul_neg,neg_div,tan_neg]

theorem coupling_half : coupling (1/2) = 1 := by
  rw [coupling,show π*(1/2)/2 = π/4 by ring,tan_pi_div_four]

theorem coupling_minus_half : coupling (-(1/2)) = -1 := by
  rw [coupling_neg,coupling_half]

theorem energy_neg_height (x y : ℝ) : energy (x,-y) = energy (x,y) := by
  simp [energy,angle,cap]

theorem untwisted_neg_height (x y : ℝ) :
    untwisted (x,-y) = conj (untwisted (x,y)) := by
  simp only [untwisted,energy_neg_height,coupling_neg,Energy.phase,Energy.r,
    neg_sq,mul_neg,neg_neg,neg_div,Complex.ofReal_neg,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I,map_neg]
  ring

theorem seam_phase (hx : x ∈ Icc (0:ℝ) 1) :
    phase h (x,1/2)*phase h (x,-(1/2)) = Angle.phase (π*h) := by
  have hp : (x,(1/2:ℝ)) ∈ cell := ⟨hx,by norm_num,by norm_num⟩
  rw [phase,phase,untwisted_neg_height,mul_mul_mul_comm,Complex.mul_conj',untwisted_unit hp]
  have ht : twist h (1/2) + twist h (-(1/2)) = π*h := by
    norm_num [twist]
    ring
  simp only [Complex.ofReal_one,one_pow,one_mul,Angle.phase,← Circle.coe_mul,
    ← Circle.exp_add,ht]

private theorem side_energy (y : ℝ) : energy (1,y) = -energy (0,y) := by
  norm_num [energy,angle]

theorem side (hk : coupling y ≠ 0) :
    phase h (1,y) = -phase h (0,y) ∧ physical h (1,y) = -physical h (0,y) := by
  let b := 2*(|coupling y|+|coupling y|⁻¹)
  have he : energy (0,y) = b := by
    simp [energy,angle,cap_formula hk,b]
  have hr : (Energy.r b (coupling y))^2 = 1 := by
    have ha : b * |coupling y| = 2*(1+(coupling y)^2) := by
      unfold b
      rw [mul_assoc,add_mul,inv_mul_cancel₀ (abs_ne_zero.mpr hk),← sq,sq_abs]
      ring
    rw [Energy.r,← ha,div_pow,neg_sq,mul_pow b (coupling y),mul_pow b |coupling y|,sq_abs]
    exact div_self (by have hb : 0 < b := by unfold b; positivity
                       positivity)
  have hs : phase h (1,y) = -phase h (0,y) := by
    rw [phase,phase,← neg_mul]
    congr 1
    simp only [untwisted,side_energy,he,Energy.phase]
    rw [show Energy.r (-b) (coupling y) = -Energy.r b (coupling y) by
      unfold Energy.r; ring,neg_sq,hr]
    simp
  refine ⟨hs,?_⟩
  simp [physical,hk,hs]
  ring

theorem cap_period (y : ℝ) (m : ℤ) : cap (y+m) = cap y := by
  rw [cap,cap,mul_add,mul_comm π (m:ℝ),sin_add_int_mul_pi,abs_mul,abs_zpow]
  simp

theorem energy_period (x y : ℝ) (m : ℤ) : energy (x,y+m) = energy (x,y) := by
  simp only [energy,angle,cap_period]

theorem seam_change (hx : x ∈ Icc (0:ℝ) 1) :
    phase h (x,1/2) = Angle.phase (π*h) / phase h (x,-(1/2)) ∧
    coupling (1/2) = -(coupling (-(1/2)))⁻¹ := by
  have hp : (x,(-(1/2):ℝ)) ∈ cell := ⟨hx,by norm_num,by norm_num⟩
  have hz : phase h (x,-(1/2)) ≠ 0 := norm_ne_zero_iff.mp ((phase_unit hp).trans_ne one_ne_zero)
  exact ⟨(eq_div_iff hz).mpr (seam_phase hx),by rw [coupling_half,coupling_minus_half]; simp⟩

end CriticalAMO.Winding
