module

public import AA_WindingPrefix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compactified energy coordinate on the winding strip -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Real

/-- arctan B extended to integer heights, where the value is π/2. -/
def cap (y : ℝ) := π/2 - arctan (|sin (π*y)|/4)

def angle (p : P) := (1-2*p.1)*cap p.2

def energy (p : P) := tan (angle p)

def coupling (y : ℝ) := tan (π*y/2)

variable {y ε : ℝ}

theorem continuous_cap : Continuous cap :=
  continuous_const.sub (continuous_arctan.comp
    ((continuous_sin.comp (continuous_const.mul continuous_id)).abs.div_const _))

theorem continuous_angle : Continuous angle :=
  (continuous_const.sub (continuous_const.mul continuous_fst)).mul (continuous_cap.comp continuous_snd)

theorem cap_lower (y : ℝ) : arctan 4 ≤ cap y := by
  have h := arctan_mono (show |sin (π*y)|/4 ≤ (4:ℝ)⁻¹ by
    linarith [abs_sin_le_one (π*y)])
  rw [arctan_inv_of_pos (by norm_num)] at h
  unfold cap
  linarith

theorem cap_upper (y : ℝ) : cap y ≤ π/2 :=
  sub_le_self _ (arctan_nonneg.mpr (by positivity))

private theorem cos_lower (z : ℝ) : 1-|z| ≤ cos z := by
  have h := abs_cos_sub_cos_le 0 z
  rw [cos_zero,zero_sub,abs_neg] at h
  linarith [(abs_le.mp h).2]

private theorem height_phase (hy : |y| ≤ ε) : |π*y| ≤ 4*ε := by
  rw [abs_mul, abs_of_pos pi_pos]
  exact mul_le_mul pi_lt_four.le hy (abs_nonneg _) (by norm_num)

theorem coupling_small (hy : |y| ≤ ε) (he : ε ≤ 1/100) :
    |coupling y| ≤ 4*ε := by
  have hε := (abs_nonneg _).trans hy
  have h : |π*y/2| ≤ 2*ε := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [height_phase hy]
  have hc : 1/2 ≤ cos (π*y/2) := by linarith [cos_lower (π*y/2)]
  rw [coupling,tan_eq_sin_div_cos,abs_div,abs_of_pos (by linarith : 0 < cos (π*y/2)),
    div_le_iff₀ (by linarith : 0 < cos (π*y/2))]
  exact abs_sin_le_abs.trans (h.trans (by
    linarith only [mul_le_mul_of_nonneg_left hc hε]))

theorem energy_edges (hy : |y| ≤ 1/100) :
    8 ≤ energy (1/100,y) ∧ energy (99/100,y) ≤ -8 := by
  let d := π/2 - angle (1/100,y)
  have hd₀ : 0 < d := by
    unfold d angle
    dsimp only
    linarith [cap_upper y,pi_pos]
  have hd₁ : d ≤ 1/20 := by
    have hs : arctan (|sin (π*y)|/4) ≤ 1/100 := by
      refine (arctan_le_self (by positivity)).trans ?_
      linarith [abs_sin_le_abs (x := π*y),height_phase hy]
    unfold d angle cap
    dsimp only
    linarith [pi_lt_four]
  have h₀ : 8 ≤ energy (1/100,y) := by
    have hsin := sin_pos_of_pos_of_lt_pi hd₀ (by linarith [pi_gt_three])
    have hc := cos_lower d
    rw [abs_of_pos hd₀] at hc
    rw [energy, show angle (1/100,y) = π/2-d by unfold d; ring,
      tan_eq_sin_div_cos,sin_pi_div_two_sub d,cos_pi_div_two_sub d,le_div_iff₀ hsin]
    linarith [sin_le hd₀.le]
  have hs : angle (99/100,y) = -angle (1/100,y) := by
    unfold angle
    dsimp only
    ring
  exact ⟨h₀,by rw [energy,hs,tan_neg]; exact neg_le_neg h₀⟩

/-- The compactified formula really is arctan B at every nonzero
finite value of the trigonometric coordinate k. -/
theorem cap_formula (hk : coupling y ≠ 0) :
    cap y = arctan (2*(|coupling y| + |coupling y|⁻¹)) := by
  let t := π*y/2
  have ht : coupling y = sin t / cos t := tan_eq_sin_div_cos _
  have hc : cos t ≠ 0 := by intro h; exact hk (by simp [ht,h])
  have hs : sin t ≠ 0 := by intro h; exact hk (by simp [ht,h])
  have hB : 0 < 2*(|coupling y| + |coupling y|⁻¹) := by positivity
  have h : |sin (π*y)|/4 = (2*(|coupling y| + |coupling y|⁻¹))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [show π*y = 2*t by unfold t; ring,sin_two_mul,abs_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),ht,abs_div]
    field_simp
    nlinarith [sq_abs (sin t),sq_abs (cos t),sin_sq_add_cos_sq t]
  rw [cap,h,arctan_inv_of_pos hB]
  ring

theorem energy_mem {p : P} {l u : ℝ} (hl : angle p ∈ Icc (arctan l) (arctan u)) :
    energy p ∈ Icc l u := by
  have hm : angle p ∈ Ioo (-(π/2)) (π/2) :=
    ⟨(neg_pi_div_two_lt_arctan l).trans_le hl.1, hl.2.trans_lt (arctan_lt_pi_div_two u)⟩
  have h₁ := strictMonoOn_tan.monotoneOn (arctan_mem_Ioo l) hm hl.1
  have h₂ := strictMonoOn_tan.monotoneOn hm (arctan_mem_Ioo u) hl.2
  simpa [energy] using And.intro h₁ h₂

end CriticalAMO.Winding
