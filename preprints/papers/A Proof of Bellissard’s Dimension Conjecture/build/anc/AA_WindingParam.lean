module

public import AA_WindingAngle
public import AA_AngleChart
public import AA_TransferSpectrum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # W1: actual signed coordinates in a finite fundamental rectangle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet
open Monodromy (Point)
open Complex (I)
open scoped ComplexConjugate

/-- The two missing corners on the middle line are the Harper ends. -/
def cell : Set P :=
  {p | p.1 ∈ Icc (0:ℝ) 1 ∧ |p.2| ≤ 1/2 ∧ (p.2 = 0 → p.1 ∈ Ioo (0:ℝ) 1)}

def twist (h y : ℝ) := π*h*max 0 (2*|y|-1/2)

def untwisted (p : P) := Energy.phase 1 (energy p) (coupling p.2)

def phase (h : ℝ) (p : P) := untwisted p * Angle.phase (twist h p.2)

def physical (h : ℝ) (p : P) :=
  if coupling p.2 = 0 then energy p
  else -(2*(1+(coupling p.2)^2)*(phase h p).im) / coupling p.2

variable {x y h : ℝ} {p : P}

theorem coupling_range (hy : |y| ≤ 1/2) : π*y/2 ∈ Ioo (-(π/2)) (π/2) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le,
    mul_le_mul_of_nonneg_left h₂ pi_pos.le,pi_pos]

theorem coupling_lower (hy : |y| ≤ 1/2) : |y| ≤ |coupling y| := by
  have h := abs_arctan_le_abs (x := coupling y)
  have hr := coupling_range hy
  rw [coupling,arctan_tan hr.1 hr.2,abs_div,abs_mul,abs_of_pos pi_pos,
    abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  exact (show |y| ≤ π*|y|/2 by
    linarith [mul_le_mul_of_nonneg_right pi_gt_three.le (abs_nonneg y),abs_nonneg y]).trans h

theorem coupling_upper (hy : |y| ≤ 1/2) : |coupling y| ≤ 1 := by
  have hr := coupling_range hy
  rw [abs_le,← arctan_le_arctan_iff,← arctan_le_arctan_iff (x := coupling y),
    coupling,arctan_tan hr.1 hr.2,arctan_neg,arctan_one]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hy
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ pi_pos.le,
    mul_le_mul_of_nonneg_left h₂ pi_pos.le]

theorem coupling_zero_iff (hy : |y| ≤ 1/2) : coupling y = 0 ↔ y = 0 := by
  constructor
  · intro h
    have he := coupling_lower hy
    rw [h,abs_zero] at he
    exact abs_nonpos_iff.mp he
  · rintro rfl; simp [coupling]

theorem energy_bound (hx : p.1 ∈ Icc (0:ℝ) 1) (hk : coupling p.2 ≠ 0) :
    |energy p| ≤ 2*(|coupling p.2|+|coupling p.2|⁻¹) := by
  rw [abs_le]
  apply energy_mem
  rw [arctan_neg,← cap_formula hk,angle]
  have hc : 0 ≤ cap p.2 := (arctan_nonneg.mpr (by norm_num : (0:ℝ) ≤ 4)).trans (cap_lower _)
  constructor <;> linarith [mul_nonneg hx.1 hc,mul_le_of_le_one_left hc hx.2]

theorem radius_bound (hx : p.1 ∈ Icc (0:ℝ) 1) :
    Energy.r (energy p) (coupling p.2) ^ 2 ≤ 1 := by
  rw [← sq_abs]
  have hr : |Energy.r (energy p) (coupling p.2)| ≤ 1 := by
    by_cases hk : coupling p.2 = 0
    · simp [Energy.r,hk]
    rw [Energy.r,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*(1+(coupling p.2)^2)),
      div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_right (energy_bound hx hk) (abs_nonneg _)).trans ?_
    rw [mul_assoc,add_mul,inv_mul_cancel₀ (abs_ne_zero.mpr hk),← sq,sq_abs]
    linarith
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hr |>.trans (by norm_num)

theorem untwisted_unit (hp : p ∈ cell) : ‖untwisted p‖ = 1 :=
  (Energy.surface (by norm_num : (1:ℝ)^2 = 1) (radius_bound hp.1)).1

theorem phase_unit (hp : p ∈ cell) : ‖phase h p‖ = 1 := by
  rw [phase,norm_mul,untwisted_unit hp,one_mul]
  exact Circle.norm_coe _

theorem twist_range (hh : h ∈ Ico (0:ℝ) 1) (hy : |y| ≤ 1/2) :
    twist h y ∈ Ico (0:ℝ) (π/2) := by
  have h₀ := hh.1
  have h₁ : max 0 (2*|y|-1/2) ≤ 1/2 := max_le (by norm_num) (by linarith)
  refine ⟨by unfold twist; positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left h₁ (mul_nonneg pi_pos.le h₀)).trans_lt ?_
  linarith [mul_lt_mul_of_pos_left hh.2 pi_pos]

theorem phase_ne_neg_one (hh : h ∈ Ico (0:ℝ) 1) (hp : p ∈ cell) : phase h p ≠ -1 := by
  have ht := twist_range hh hp.2.1
  let z := Angle.phase (twist h p.2)
  have hu : z * conj z = 1 := by
    rw [Complex.mul_conj',show ‖z‖ = 1 from Circle.norm_coe _]
    simp
  have hz : 0 < z.re := by
    unfold z Angle.phase
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
      mul_zero,zero_mul,sub_zero,add_zero]
    exact cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le ht.1,ht.2⟩
  have hp' : 0 ≤ (untwisted p).re := by
    simp [untwisted,Energy.phase]
  intro he
  change untwisted p * z = -1 at he
  have h₁ := congrArg (fun a : ℂ => a * conj z) he
  simp only [mul_assoc,hu,mul_one,neg_one_mul] at h₁
  rw [h₁,Complex.neg_re,Complex.conj_re] at hp'
  linarith

theorem phase_center (hy : |p.2| ≤ 1/4) : phase h p = untwisted p := by
  have ht : twist h p.2 = 0 := by
    rw [twist,max_eq_left (by linarith : 2*|p.2|-1/2 ≤ 0),mul_zero]
  simp [phase,ht,Angle.phase]

theorem physical_center (hy : |p.2| ≤ 1/4) : physical h p = energy p := by
  by_cases hk : coupling p.2 = 0
  · simp [physical,hk]
  rw [physical,ite_eq_right hk,phase_center hy]
  simp only [untwisted,Energy.phase,Complex.add_im,Complex.ofReal_im,
    Complex.mul_im,Complex.ofReal_re,Complex.I_im,zero_mul,mul_one,add_zero,zero_add]
  unfold Energy.r
  field_simp

private theorem surface_of_im {s : ℂ} {k e : ℝ} (hs : ‖s‖ = 1)
    (he : e * k + 2*(1+k^2)*s.im = 0) : RealUpper.Surface e s k := by
  have hu : s.re ^ 2 + s.im ^ 2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hs,one_pow]
  have h := (Energy.unit_pair hu).2
  rw [Complex.re_add_im] at h
  have he' : (e:ℂ) * k + 2*(1+(k:ℂ)^2)*s.im = 0 := by exact_mod_cast he
  rw [RealUpper.Surface,h,mul_pow,Complex.I_sq]
  linear_combination s * I * he'

theorem surface (hp : p ∈ cell) :
    RealUpper.Surface (physical h p) (phase h p) (coupling p.2) := by
  by_cases hk : coupling p.2 = 0
  · have hz := (coupling_zero_iff hp.2.1).mp hk
    have hy : |p.2| ≤ 1/4 := by rw [hz]; norm_num
    rw [phase_center hy,physical_center hy]
    exact (Energy.surface (by norm_num : (1:ℝ)^2 = 1) (radius_bound hp.1)).2
  apply surface_of_im (phase_unit hp)
  rw [physical,ite_eq_right hk,div_mul_cancel₀ _ hk,neg_add_cancel]

def point (h : ℝ) (p : P) (hp : p ∈ cell) : Point :=
  ⟨physical h p,phase h p,coupling p.2,phase_unit hp,surface hp⟩

end CriticalAMO.Winding
