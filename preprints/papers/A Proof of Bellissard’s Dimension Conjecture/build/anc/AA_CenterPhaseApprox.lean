module

public import AA_Chambers
import Mathlib.Tactic.LinearCombination

/-! # Approximate any phase by a prescribed Chambers twist -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Filter
open scoped Topology Real

def approxPhase (θ : ℝ) (q : ℕ) : ℝ :=
  θ + (1/4 - Int.fract (q * θ)) / q

theorem approxPhase_pow {q : ℕ} (hq : 0 < q) (θ : ℝ) :
    (Circle.exp (2*π*approxPhase θ q) : ℂ)^q = Complex.I := by
  have he : (q:ℝ) * (2*π*approxPhase θ q) =
      ⌊q*θ⌋ * (2 * π) + π/2 := by
    have hn : (q:ℝ) ≠ 0 := by positivity
    unfold approxPhase Int.fract
    field_simp
    ring
  rw [← Circle.coe_pow, ← Circle.exp_natCast_mul, he, Circle.exp_add, Circle.exp_intCast_mul,
    Circle.exp_two_pi, one_zpow, one_mul, Circle.coe_exp]
  push_cast
  exact Complex.exp_pi_div_two_mul_I

theorem approxPhase_error (θ : ℝ) (q : ℕ) :
    |approxPhase θ q - θ| ≤ 1 / (q:ℝ) := by
  rw [approxPhase, add_sub_cancel_left, abs_div, abs_of_nonneg (show 0 ≤ (q:ℝ) by positivity)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg (q*θ), Int.fract_lt_one (q*θ)]

variable {q : ℕ → ℕ}

theorem tendsto_approxPhase (hq : Tendsto q atTop atTop) (θ : ℝ) :
    Tendsto (fun n => approxPhase θ (q n)) atTop (𝓝 θ) := by
  have hn : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hn) (fun _ => norm_nonneg _) ?_
  exact fun n => by simpa only [Real.norm_eq_abs] using approxPhase_error θ (q n)

theorem tendsto_centerPhase (hq : Tendsto q atTop atTop) :
    Tendsto (fun n => (centerPhase (q n) : ℂ)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n => (q n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hq
  have hd := (tendsto_const_nhds (x := π/2)).div_atTop hn
  have hc : Continuous (fun x : ℝ => (Circle.exp x : ℂ)) :=
    continuous_subtypeVal.comp Circle.exp.continuous
  simpa only [Function.comp_def, centerPhase, Circle.exp_zero, Circle.coe_one]
    using (hc.tendsto 0).comp hd

theorem tendsto_denominator {r : ℕ → ℝ} {α : ℝ}
    (hα : Irrational α) (hr : Tendsto r atTop (𝓝 α)) (hq : ∀ n, 0 < q n)
    (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n)) : Tendsto q atTop atTop := by
  have hc : Continuous root := continuous_subtypeVal.comp
    (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have ht : Tendsto (fun n => root (r n)) atTop (𝓝 (root α)) := (hc.tendsto α).comp hr
  apply tendsto_atTop.mpr
  intro m
  induction m with
  | zero => exact .of_forall fun _ => Nat.zero_le _
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact .of_forall hq
    have hne : (root α)^m ≠ 1 := by
      intro he
      apply hm
      apply RotationJet.rot_infinite hα
      simpa only [root, pow_zero] using he
    filter_upwards [ih, (ht.pow m).eventually_ne hne] with n hmn hn
    have hh : q n ≠ m := fun he => hn (he ▸ (hη n).pow_eq_one)
    omega

end CriticalAMO.Chambers
