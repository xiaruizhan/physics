module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Matching the two translation rates in W5

The two periodic errors can be averaged on a rectangle of side
lengths 1 and h. The leftover shift acts only on the starting
argument of b, in a fixed compact interval.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open MeasureTheory intervalIntegral Set
open scoped Topology

def MeanStep (b : ℝ → ℝ) (d T U : ℝ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, ∃ u : ℝ → ℝ, Continuous u ∧ Function.Periodic u 1 ∧
    (∀ x : ℝ, |b (x+n*d) - b x - u (x/T)| ≤ C) ∧
    |(∫ x in (0:ℝ)..1, u x) - n*U| ≤ C

variable {b u v : ℝ → ℝ} {h U V C : ℝ}

theorem periodic_average (hp : Function.Periodic u 1) (y : ℝ) :
    (∫ x in (0:ℝ)..1, u (x+y)) = ∫ x in (0:ℝ)..1, u x := by
  rw [integral_comp_add_right,zero_add,add_comm 1 y,hp.intervalIntegral_add_eq y 0,zero_add]

theorem periodic_rescale (hh : 0 < h) (hp : Function.Periodic v 1) (y r : ℝ) :
    (∫ x in (0:ℝ)..h, v ((x+y+r)/h)) = h * ∫ x in (0:ℝ)..1, v x := by
  simp_rw [add_assoc,add_div _ (y+r) h]
  rw [integral_comp_div_add _ hh.ne',zero_div,zero_add,div_self hh.ne',
    add_comm (1:ℝ),hp.intervalIntegral_add_eq _ 0,zero_add,smul_eq_mul]

theorem compare_average (hh : 0 < h) (hu : Continuous u) (hv : Continuous v)
    (pu : Function.Periodic u 1) (pv : Function.Periodic v 1)
    (r : ℝ) (hcomp : ∀ t ∈ Icc (0:ℝ) (1+h), |u t - v ((t+r)/h)| ≤ C) :
    |(∫ x in (0:ℝ)..1, u x) - ∫ x in (0:ℝ)..1, v x| ≤ C := by
  let g := fun x y : ℝ => v ((x+y+r)/h)
  let G := fun x : ℝ => ∫ y in (0:ℝ)..1, g x y
  have hg : Continuous g.uncurry := by unfold g Function.uncurry; fun_prop
  have hG : Continuous G := continuous_parametric_intervalIntegral_of_continuous' hg 0 1
  have hs : (∫ x in (0:ℝ)..h, G x) = h * ∫ x in (0:ℝ)..1, v x := by
    have hi : IntegrableOn g.uncurry (uIoc (0:ℝ) h ×ˢ uIoc (0:ℝ) 1) :=
      (hg.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    unfold G
    rw [intervalIntegral_intervalIntegral_swap hi]
    simp only [g,periodic_rescale hh pv,intervalIntegral.integral_const,sub_zero,one_smul]
  have hp : ∀ x ∈ uIoc (0:ℝ) h, ‖(∫ y in (0:ℝ)..1, u y) - G x‖ ≤ C := by
    intro x hx
    have h₁ : Continuous (fun y => u (y+x)) := by fun_prop
    rw [← periodic_average pu x]
    unfold G
    rw [← integral_sub (h₁.intervalIntegrable _ _) ((hg.uncurry_left x).intervalIntegrable _ _)]
    have hb : ∀ y ∈ uIoc (0:ℝ) 1, ‖u (y+x) - g x y‖ ≤ C := by
      intro y hy
      rw [uIoc_of_le hh.le] at hx
      rw [uIoc_of_le zero_le_one] at hy
      rw [Real.norm_eq_abs,add_comm y x]
      exact hcomp (x+y) ⟨add_nonneg hx.1.le hy.1.le,by linarith [hx.2,hy.2]⟩
    simpa using norm_integral_le_of_norm_le_const hb
  have hd := norm_integral_le_of_norm_le_const hp
  rw [integral_sub (continuous_const.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
    hs,intervalIntegral.integral_const,sub_zero,smul_eq_mul,← mul_sub,Real.norm_eq_abs,
    abs_mul,abs_of_pos hh,mul_comm C h] at hd
  exact le_of_mul_le_mul_left hd hh

/-- The rates of a common continuous lift along the h- and unit
translations. No irrationality or uniform orbit limit is needed. -/
theorem mean_scale (hh : 0 < h) (hb : Continuous b)
    (hu : MeanStep b h 1 U) (hv : MeanStep b 1 h V) : U = h * V := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hv
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2+h)).exists_bound_of_continuousOn
    hb.continuousOn
  by_contra he
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  obtain ⟨n,hn⟩ := exists_nat_gt ((2*(K+A+B)+|V|) / |U-h*V|)
  rw [div_lt_iff₀ hp,← Nat.abs_cast n,← abs_mul] at hn
  let m := ⌊(n:ℝ)*h⌋₊
  let r := (n:ℝ)*h - m
  have hr : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have hr' : r ≤ 1 := by
    unfold r m
    linarith [Nat.lt_floor_add_one ((n:ℝ)*h)]
  obtain ⟨u,hu,pu,ha,ha'⟩ := hA n
  obtain ⟨v,hv,pv,hb',hb''⟩ := hB m
  have him : |(∫ x in (0:ℝ)..1, u x) - ∫ x in (0:ℝ)..1, v x| ≤ 2*K+A+B := by
    apply compare_average hh hu hv pu pv r
    intro t ht
    have h₁ := ha t
    rw [div_one] at h₁
    have h₂ := hb' (t+r)
    rw [mul_one,show t + r + m = t + n*h by unfold r; ring] at h₂
    have h₃ := hK t ⟨ht.1,by linarith [ht.2]⟩
    have h₄ := hK (t+r) ⟨add_nonneg ht.1 hr,by linarith [ht.2]⟩
    rw [Real.norm_eq_abs] at h₃ h₄
    rw [abs_le] at h₁ h₂ h₃ h₄ ⊢
    constructor <;> linarith
  have hV : |((n:ℝ)*h-m)*V| ≤ |V| := by
    rw [abs_mul,abs_of_nonneg hr]
    exact mul_le_of_le_one_left (abs_nonneg _) hr'
  apply hn.not_ge
  rw [abs_le] at ha' hb'' him hV ⊢
  constructor <;> linarith

end CriticalAMO.Winding
