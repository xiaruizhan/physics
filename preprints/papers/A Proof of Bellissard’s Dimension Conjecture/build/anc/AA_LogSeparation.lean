module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Double logarithmic distortion, including both signs of the displacement -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Set Real

variable {a b C x y : ℝ} {f : ℝ → ℝ}

theorem mean_le (hc : ContinuousOn f (uIcc a b))
    (hd : ∀ t ∈ uIoo a b, ∃ v, HasDerivAt f v t ∧ |v| ≤ C) :
    |f b - f a| ≤ C * |b - a| := by
  have aux (p q : ℝ) (hp : p < q) (hc : ContinuousOn f (Icc p q))
      (hd : ∀ t ∈ Ioo p q, ∃ v, HasDerivAt f v t ∧ |v| ≤ C) :
      |f q - f p| ≤ C * |q-p| := by
    have hf (t : ℝ) (ht : t ∈ Ioo p q) : HasDerivAt f (deriv f t) t := by
      obtain ⟨_,hv,_⟩ := hd t ht
      exact hv.differentiableAt.hasDerivAt
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hp hc hf
    obtain ⟨v,hv,hb⟩ := hd t ht
    rw [hv.deriv] at he
    rwa [he, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hp.ne'))] at hb
  rcases lt_trichotomy a b with h|rfl|h
  · rw [uIcc_of_lt h] at hc
    rw [uIoo_of_lt h] at hd
    exact aux _ _ h hc hd
  · simp
  rw [uIcc_of_gt h] at hc
  rw [uIoo_of_gt h] at hd
  rw [abs_sub_comm,abs_sub_comm b]
  exact aux _ _ h hc hd

def gauge (x : ℝ) := log 32 - log x

theorem gauge_eq (hx : x ≠ 0) : gauge x = log (32/|x|) := by
  rw [log_div (by norm_num) (abs_ne_zero.mpr hx), log_abs,gauge]

theorem gauge_pos (hx : x ≠ 0) (hu : |x| ≤ 16) : 0 < gauge x := by
  rw [gauge_eq hx]
  apply log_pos
  rw [lt_div_iff₀ (abs_pos.mpr hx)]
  linarith

theorem log_gauge (hc : ContinuousOn f (uIcc a b))
    (hb : ∀ t ∈ uIcc a b, f t ≠ 0 ∧ |f t| ≤ 16)
    (hd : ∀ t ∈ uIoo a b, ∃ v, HasDerivAt f v t ∧
      |v| ≤ C * |f t| * log (32 / |f t|)) :
    |log (gauge (f b)) - log (gauge (f a))| ≤ C * |b-a| := by
  have hp (t) (ht : t ∈ uIcc a b) := gauge_pos (hb t ht).1 (hb t ht).2
  refine mean_le (f := fun t => log (gauge (f t))) ?_ ?_
  · exact (continuousOn_const.sub (hc.log (fun t ht => (hb t ht).1))).log
      (fun t ht => (hp t ht).ne')
  intro t ht
  obtain ⟨v,hv,hb'⟩ := hd t ht
  have h₁ := (hb t (uIoo_subset_uIcc_self ht)).1
  have h₂ := hp t (uIoo_subset_uIcc_self ht)
  refine ⟨_,((hv.log h₁).const_sub (log 32)).log h₂.ne',?_⟩
  change |-(v / f t) / gauge (f t)| ≤ C
  rw [abs_div,abs_neg,abs_div,abs_of_pos h₂,div_le_iff₀ h₂,
    div_le_iff₀ (abs_pos.mpr h₁),gauge_eq h₁,mul_right_comm]
  exact hb'

/-- Inverse Hölder estimate in the direction required for Hausdorff
dimension. The loss depends only on C times the length of the motion. -/
theorem inverse {ε : ℝ} (hc : ContinuousOn f (uIcc a b))
    (hb : ∀ t ∈ uIcc a b, f t ≠ 0 ∧ |f t| ≤ 16)
    (hd : ∀ t ∈ uIoo a b, ∃ v, HasDerivAt f v t ∧
      |v| ≤ C * |f t| * log (32 / |f t|)) (he : C * |b-a| ≤ ε) :
    |f a| ≤ 32 * |f b| ^ exp (-ε) := by
  have ha := hb a left_mem_uIcc
  have hb' := hb b right_mem_uIcc
  have h₁ := gauge_pos ha.1 ha.2
  have h₂ := gauge_pos hb'.1 hb'.2
  have hg := (abs_le.mp ((log_gauge hc hb hd).trans he)).2
  have ht : exp (-ε) * gauge (f b) ≤ gauge (f a) := by
    nth_rw 1 [← exp_log h₂]
    rw [← exp_add,← Real.le_log_iff_exp_le h₁]
    linarith
  rw [rpow_def_of_pos (abs_pos.mpr hb'.1),← Real.log_le_log_iff
    (abs_pos.mpr ha.1) (by positivity),log_mul (by norm_num) (by positivity),
    log_exp,log_abs,log_abs]
  unfold gauge at ht
  linarith [mul_nonneg (exp_pos (-ε)).le (log_nonneg (by norm_num : (1 : ℝ) ≤ 32))]

end CriticalAMO.Distortion
