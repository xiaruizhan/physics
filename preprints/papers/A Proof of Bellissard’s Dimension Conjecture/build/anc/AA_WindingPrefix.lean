module

public import AA_WindingStep
public import AA_GaussConvergent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Uniform transverse control along every prefix (W9)

The argument uses only the normalized one-step hypotheses, so no
probabilistic assumptions are needed on the digit path.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Gauss

def Chain (F : ℕ → P → P) (L : ℕ → P → ℝ) (r : ℕ → ℝ) (a : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ i, Step (F i) (L i) (L (i+1)) (r i) (r (i+1)) (a i) C

def prev (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => denom a n

def slope (a : ℕ → ℕ) (n : ℕ) : ℝ := prev a n / (denom a n : ℝ)

def arc (F : ℕ → P → P) : ℕ → ℝ → P
  | 0 => fun t => (t,0)
  | n+1 => fun t => F n (arc F n t)

def displacement (F : ℕ → P → P) (a : ℕ → ℕ) (n : ℕ) (t : ℝ) : ℝ :=
  (arc F n t).2 - slope a n * (arc F n t).1

def allowance (C : ℝ) := (7*C + 2) + 2*(9*C + 2)

variable {F : ℕ → P → P} {L : ℕ → P → ℝ} {r : ℕ → ℝ} {a : ℕ → ℕ} {C : ℝ}

namespace Chain

variable (H : Chain F L r a C)
include H

theorem data : DenomData a (denom a) :=
  denom_data (fun i => (H i).digit_pos)

theorem continuous (n : ℕ) : Continuous (arc F n) := by
  induction n with
  | zero => exact continuous_id.prodMk continuous_const
  | succ n ih => exact (H n).continuous.comp ih

theorem left (n : ℕ) : arc F n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [arc,ih,(H n).zero]

omit H in
theorem denom_step (a : ℕ → ℕ) (n : ℕ) :
    denom a (n+1) = a n * denom a n + prev a n := by
  cases n
  · simp [denom,prev]
  · rfl

theorem right (n : ℕ) : arc F n 1 = ((denom a n : ℝ),(prev a n : ℝ)) := by
  induction n with
  | zero => simp [arc,denom,prev]
  | succ n ih =>
    have h := (H n).lattice 0 (denom a n, prev a n)
    simp only [arc,ih,denom_step a n,prev.eq_2]
    simpa [embed,LabelLattice.step,(H n).zero] using h

theorem slope_bounds (n : ℕ) : slope a n ∈ Icc (0:ℝ) 1 := by
  have hd : 0 < (denom a n : ℝ) := Nat.cast_pos.mpr (H.data.positive n)
  refine ⟨by unfold slope; positivity, (div_le_iff₀ hd).mpr ?_⟩
  rw [one_mul]
  apply Nat.cast_le.mpr
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact H.data.mono (Nat.le_succ n)

theorem slope_step (n : ℕ) :
    slope a (n+1) * ((a n : ℝ) + slope a n) = 1 := by
  have hd : 0 < (denom a n : ℝ) := Nat.cast_pos.mpr (H.data.positive n)
  have ha : 0 < (a n : ℝ) := Nat.cast_pos.mpr (H n).digit_pos
  unfold slope
  rw [prev.eq_2, denom_step]
  push_cast
  field_simp

theorem two_step (n : ℕ) : slope a (n+1) * slope a n ≤ 1/2 := by
  have hs := (H.slope_bounds n).2.trans (H n).n_one
  linarith only [mul_le_mul_of_nonneg_left hs (H.slope_bounds (n+1)).1,H.slope_step n]

theorem scale (n : ℕ) : slope a (n+1) / r n ≤ 2 := by
  rw [div_eq_mul_inv,(H n).digit]
  obtain ⟨hs,ht⟩ := H.slope_bounds (n+1)
  have h₁ := (mul_le_of_le_one_right hs (H n).range'.2).trans ht
  linarith only [h₁, mul_nonneg hs (H.slope_bounds n).1,H.slope_step n]

private theorem scaled_horizontal (n : ℕ) (p : P) :
    |slope a (n+1) * ((F n p).1 - ((a n : ℝ) * p.1 + p.2))| ≤ 2*(9*C+2) := by
  have hs := (H.slope_bounds (n+1)).1
  rw [abs_mul,abs_of_nonneg hs]
  refine (mul_le_mul_of_nonneg_left ((H n).w8 p).2 hs).trans ?_
  have hC := (H n).nonneg
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_right (H.scale n) (by positivity)

/-- The inhomogeneous part of the transverse recurrence stays bounded
even at large digits. -/
theorem recurrence (n : ℕ) (t : ℝ) :
    |displacement F a (n+1) t| ≤ slope a (n+1) * |displacement F a n t| + allowance C := by
  let p := arc F n t
  have he : displacement F a (n+1) t =
      -(slope a (n+1) * displacement F a n t) +
      (((F n p).2 - p.1) - slope a (n+1) * ((F n p).1 - ((a n : ℝ) * p.1 + p.2))) := by
    change (F n p).2 - slope a (n+1) * (F n p).1 =
      -(slope a (n+1) * (p.2 - slope a n * p.1)) + _
    linarith only [congrArg (fun z => z * p.1) (H.slope_step n)]
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_
    ((abs_sub _ _).trans (add_le_add ((H n).w8 p).1 (H.scaled_horizontal n p))))
  rw [abs_neg,abs_mul,abs_of_nonneg (H.slope_bounds (n+1)).1]

theorem recurrence_two (n : ℕ) (t : ℝ) :
    |displacement F a (n+2) t| ≤ (1/2) * |displacement F a n t| + 2 * allowance C := by
  obtain ⟨hs,ht⟩ := H.slope_bounds (n+2)
  have h₁ := mul_le_mul_of_nonneg_left (H.recurrence n t) hs
  have h₂ := mul_le_mul_of_nonneg_right (H.two_step (n+1)) (abs_nonneg (displacement F a n t))
  have hC := (H n).nonneg
  have h₃ := mul_le_of_le_one_left (show 0 ≤ allowance C by unfold allowance; positivity) ht
  linarith only [H.recurrence (n+1) t,h₁,h₂,h₃]

/-- Uniform in both the prefix length and the starting parameter. -/
theorem w9 (n : ℕ) (t : ℝ) : |displacement F a n t| ≤ 4 * allowance C := by
  have hC := (H 0).nonneg
  have h₀ : 0 ≤ allowance C := by unfold allowance; positivity
  have he : displacement F a 0 t = 0 := by simp [displacement,arc,slope,prev]
  induction n using Nat.twoStepInduction with
  | zero => rw [he,abs_zero]; positivity
  | one =>
    have h₁ := H.recurrence 0 t
    rw [he,abs_zero,mul_zero,zero_add] at h₁
    linarith
  | more n ih _ => linarith only [ih,H.recurrence_two n t]

end Chain

/-- First hit of the upper level, then last preceding hit of the lower
level. No monotonicity of the parametrization is required. -/
theorem crossing {f : ℝ → ℝ} {x y l u : ℝ} (hxy : x ≤ y) (hf : ContinuousOn f (Icc x y))
    (hl : f x ≤ l) (hlu : l < u) (hu : u ≤ f y) :
    ∃ b c : ℝ, x ≤ b ∧ b < c ∧ c ≤ y ∧ f b = l ∧ f c = u ∧
      MapsTo f (Icc b c) (Icc l u) := by
  have hK {r s : ℝ} (hs : ContinuousOn f (Icc r s)) (z : ℝ) :
      IsCompact {t ∈ Icc r s | f t = z} :=
    isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hs continuousOn_const)
      (fun _ h => h.1)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxy hf ⟨hl.trans hlu.le, hu⟩
  obtain ⟨c,⟨⟨hxc,hcy⟩,hc⟩,hcmin⟩ := (hK hf u).exists_isLeast ⟨t,ht,he⟩
  have hfc := hf.mono (Icc_subset_Icc le_rfl hcy)
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxc hfc ⟨hl, hlu.le.trans hc.ge⟩
  obtain ⟨b,⟨⟨hxb,hbc⟩,hb⟩,hbmax⟩ := (hK hfc l).exists_isGreatest ⟨t,ht,he⟩
  refine ⟨b,c,hxb,hbc.lt_of_ne ?_,hcy,hb,hc,?_⟩
  · exact fun h => hlu.ne (hb.symm.trans ((congrArg f h).trans hc))
  intro s hs
  have hxs := hxb.trans hs.1
  constructor
  · by_contra! hl'
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hs.2
      (hfc.mono (Icc_subset_Icc hxs le_rfl)) ⟨hl'.le,hlu.le.trans hc.ge⟩
    have htb := hbmax (a := t) ⟨⟨hxs.trans ht.1,ht.2⟩,he⟩
    exact hl'.ne ((congrArg f (le_antisymm (ht.1.trans htb) hs.1)).trans hb)
  · by_contra! hu'
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hxs
      (hfc.mono (Icc_subset_Icc le_rfl hs.2)) ⟨hl.trans hlu.le,hu'.le⟩
    have hct := hcmin (a := t) ⟨⟨ht.1,ht.2.trans (hs.2.trans hcy)⟩,he⟩
    exact hu'.ne (hc.symm.trans (congrArg f (le_antisymm (hct.trans ht.2) hs.2)))

def heightBound (C : ℝ) := 4 * allowance C + 1

/-- The input strip in the first paragraph of §6, before the choice of
the energy subarc. Normalizing every lift at zero makes m=0 possible. -/
theorem Chain.input (H : Chain F L r a C) (n : ℕ) :
    ∃ b c : ℝ, 0 ≤ b ∧ b < c ∧ c ≤ 1 ∧
      (arc F n b).1 = 0 ∧ (arc F n c).1 = 1/2 ∧
      ∀ t ∈ Icc b c, (arc F n t).1 ∈ Icc (0:ℝ) (1/2) ∧
        |(arc F n t).2| ≤ heightBound C := by
  have hr : 1/2 ≤ (arc F n 1).1 := by
    rw [H.right]
    have hq : (1:ℝ) ≤ denom a n := by exact_mod_cast H.data.positive n
    exact le_trans (by norm_num) hq
  obtain ⟨b,c,hb,hbc,hc,hl,hu,h⟩ := crossing zero_le_one
    (H.continuous n).fst.continuousOn (l := 0) (by rw [H.left]; exact le_rfl)
      (by norm_num) hr
  refine ⟨b,c,hb,hbc,hc,hl,hu,?_⟩
  intro t ht
  have hx : (arc F n t).1 ∈ Icc (0:ℝ) (1/2) := h ht
  refine ⟨hx,?_⟩
  have hw := H.w9 n t
  unfold displacement at hw
  have hs := H.slope_bounds n
  have h₀ := mul_nonneg hs.1 hx.1
  have h₁ := (mul_le_of_le_one_left hx.1 hs.2).trans hx.2
  unfold heightBound
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hw).1,(abs_le.mp hw).2])

end CriticalAMO.Winding
