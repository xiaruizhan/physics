module

public import AA_W10Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The frozen integral and its strict variation on the near-edge band -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Frozen
open Set Real MeasureTheory intervalIntegral

def tau (e x : ℝ) := e/2 - cos (2*π*x)

def profile (e : ℝ) := (∫ x in (0:ℝ)..1, arccos (tau e x)) / π

variable {e e' : ℝ}

theorem tau_cont (e : ℝ) : Continuous (fun x => arccos (tau e x)) := by
  unfold tau; fun_prop

theorem profile_strict (hl : 0 ≤ e) (hm : e < e') (hu : e' ≤ 4) :
    profile e' < profile e := by
  apply div_lt_div_of_pos_right _ pi_pos
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (tau_cont e').continuousOn (tau_cont e).continuousOn ?_ ⟨0,⟨le_rfl,zero_le_one⟩,?_⟩
  · intro x _
    exact arccos_le_arccos (by unfold tau; linarith)
  · simp only [tau,mul_zero,cos_zero]
    exact arccos_lt_arccos (by linarith) (by linarith) (by linarith)

private theorem iter_zero_freq (M : Loop) (n : ℕ) (x : ℝ) : M.iter 0 n x = (M x)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Loop.iter_succ,ih,mul_zero,add_zero,pow_succ']

theorem profile_eq (M : Loop) (hd : ∀ x, (M x).A.det = 1)
    (he : ∀ x, (lin (M x).A).re = tau e x)
    (hx : ∀ x, 0 < (lin (M x).A).re) (hy : ∀ x, (lin (M x).A).im < 0)
    (ha : ∀ x, (M x).l.im ∈ Ioc (-(π/2)) 0) :
    -M.U 0 / π = profile e := by
  let T := ∫ x in (0:ℝ)..1, arccos (tau e x)
  have h (n : ℕ) : |M.avg 0 n + n*T| ≤ π/2 := by
    have ht : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖M.theta 0 n x + n*arccos (tau e x)‖ ≤ π/2 := by
      intro x _
      rw [Real.norm_eq_abs,Loop.theta,iter_zero_freq,← he]
      exact (power_bound (hd x) (hx x) (hy x) (ha x) n).le
    have hf := norm_integral_le_of_norm_le_const ht
    rw [integral_add (g := fun x => (n:ℝ)*arccos (tau e x))
       ((M.theta_cont 0 n).intervalIntegrable _ _)
       ((continuous_const.mul (tau_cont e)).intervalIntegrable _ _),
       intervalIntegral.integral_const_mul,Real.norm_eq_abs] at hf
    simpa [Loop.avg,T] using hf
  have hu : M.U 0 + T = 0 := by
    by_contra hn
    obtain ⟨n,hn⟩ := exists_nat_gt (π / |M.U 0 + T|)
    have ht := (div_lt_iff₀ (abs_pos.mpr ‹M.U 0 + T ≠ 0›)).mp hn
    rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),← abs_mul] at ht
    have hb := abs_le.mp (M.approx 0 n)
    exact ht.not_ge (abs_le.mpr (by constructor <;> linarith [abs_le.mp (h n)]))
  change -M.U 0 / π = T / π
  rw [show -M.U 0 = T by linarith]

end CriticalAMO.RealWinding.Frozen
