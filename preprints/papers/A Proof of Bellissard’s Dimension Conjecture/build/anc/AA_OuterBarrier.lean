module

public import AA_GridGrowth
public import AA_RightHalfPlane

/-! # The high-energy anchor on the Harper line

The argument needs no formula for the Lyapunov exponent, and no
control of the frame with respect to the small frequency.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix RealUpper GaussianEnd Tangent
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise

variable {h e E k : ℝ} {s : ℂ}

theorem inv_norm_le {A : Mat} (ha : A.det = 1) : ‖A⁻¹‖ ≤ ‖A‖ := by
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def,ha,adjugate_fin_two] <;>
    exact Matrix.norm_apply_le_norm _

theorem coeff_bound (e : ℝ) (hs : ‖s‖ = 1) (hk : |k| ≤ 1) :
    ‖c0 e s (I*k)‖ ≤ |e|+1 ∧ ‖p0 (I*k)‖ ≤ 1 ∧ ‖q0 (I*k)‖ ≤ 1 := by
  have ht : ‖I*(k:ℂ)‖ ≤ 1 := by simpa [norm_mul]
  have hb : ‖s*(I*k)‖ ≤ 1 := by rw [norm_mul,hs,one_mul]; exact ht
  have he : ‖(e:ℂ)-s*(I*k)‖ ≤ |e|+1 := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real,Real.norm_eq_abs]; exact add_le_add_right hb _)
  refine ⟨(Matrix.norm_le_iff (by positivity)).mpr ?_,(Matrix.norm_le_iff zero_le_one).mpr ?_,
    (Matrix.norm_le_iff zero_le_one).mpr ?_⟩
  all_goals intro i j; fin_cases i <;> fin_cases j <;> simp [c0,p0,q0,hs,he,hk]
  linarith [abs_nonneg e]

theorem transfer_bound (e : ℝ) (hs : ‖s‖ = 1) (hk : |k| ≤ 1) (x : ℝ) :
    ‖raw e s k x‖ ≤ |e| + 3 := by
  obtain ⟨ha,hp,hq⟩ := coeff_bound e hs hk
  have hx : ‖phase x‖ = 1 := by simp [norm_phase]
  unfold raw LaurentEnd.transfer ConePairing.laurent
  simp only [id_eq]
  apply (norm_sub_le _ _).trans
  apply le_trans (add_le_add_left (norm_sub_le _ _) _)
  rw [norm_smul,norm_smul,norm_inv,hx,inv_one]
  linarith

theorem energy_times_height (hs : ‖s‖ = 1) (he : Surface e s k)
    (hk : |k| ≤ 1) : |e| * |k| ≤ 4 := by
  have hu : ‖1 - (I*(k:ℂ))^2‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    nlinarith [abs_nonneg k]
  have hv : ‖s^2 - 1‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    rw [norm_one,norm_pow,hs]
    norm_num
  have hf := congrArg norm (eq_neg_of_add_eq_zero_left he)
  simp only [norm_mul,norm_neg,hs,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    one_mul,mul_one] at hf
  rw [hf]
  exact (mul_le_mul hu hv (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem high_rate (hE : 5 ≤ |E|) (hh : 0 < h)
    (hs : ‖s‖ = 1) (he : Surface e s k) (hk : |k| ≤ 1)
    (H : Step h (raw E (-1) 0) (raw e s k)) :
    Real.log 2 ≤ h * Real.log (2 * (|e| + 3)) := by
  let q : Point := ⟨e,s,k,hs,he⟩
  obtain ⟨G⟩ := H.grid hh q.sl q.period
  refine G.rate q.sl (harper_expands hE h) (by norm_num) (by linarith [abs_nonneg e])
    (fun x v => (action_bound _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((inv_norm_le (q.sl x)).trans (transfer_bound e hs hk x)) (by norm_num)) (norm_nonneg _)

theorem high_small (hE : 5 ≤ |E|) (hh : 0 < h) (hh' : h ≤ 1/8)
    (hs : ‖s‖ = 1) (he : Surface e s k) (hk : |k| ≤ 1)
    (H : Step h (raw E (-1) 0) (raw e s k)) :
    k^2 ≤ Real.exp (-(Real.log 2/h)) := by
  by_cases h0 : k = 0
  · rw [h0]; simpa using (Real.exp_pos (-(Real.log 2/h))).le
  have hn : 0 < |k| := abs_pos.mpr h0
  have hr := high_rate hE hh hs he hk H
  have hb : 2*(|e|+3)*|k| ≤ (2:ℝ)^4 := by
    linarith [energy_times_height hs he hk]
  have hu := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hn.ne',Real.log_pow] at hu
  norm_num at hu
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 8*Real.log 2 ≤ Real.log 2 / h :=
    (le_div_iff₀ hh).mpr (by nlinarith [mul_le_mul_of_nonneg_left hh' h2.le])
  rw [← sq_abs,← Real.log_le_log_iff (by positivity : 0 < |k|^2) (Real.exp_pos _),
    Real.log_exp,Real.log_pow]
  norm_num
  linarith [(div_le_iff₀' hh).mpr hr]

open Barrier in
/-- The half-plane maximum estimate selects the small chart. Therefore
no bound on the *output* height is required as an extra hypothesis. -/
theorem outer_barrier {g : ℂ → ℂ} {K : ℝ} {m : ℕ}
    (hh : 0 < h) (hh' : h ≤ 1/8)
    (hf : HolRight g) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ K * (1 + ‖z‖)^m)
    (hb : ∀ z : ℂ, z.re = 0 → ‖g z‖ ≤ 1)
    (href : ∀ z : ℂ, 0 ≤ z.re → ‖g (star z)‖ = ‖g z‖)
    (hm : ∀ E : ℝ, 5 ≤ E → ∃ q : Point, Step h (harper E).matrix q.matrix ∧ ‖g E‖ = q.k^2)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖g x‖ ≤ Real.exp (-(Real.log 2 * rate * min x 1 / h)) := by
  apply propagate_polynomial hf hK hg hb href (Real.log_pos (by norm_num)) hh _ x hx
  intro E hE
  obtain ⟨q,H,he⟩ := hm E hE
  have hc := halfplane hf hK hg hb E (by rw [Complex.ofReal_re]; linarith)
  rw [he] at hc ⊢
  have hk : |q.k| ≤ 1 := by nlinarith [sq_abs q.k]
  exact high_small (hE.trans (le_abs_self E)) hh hh' q.phase_unit q.surface hk H

end CriticalAMO.Monodromy
