module

public import AA_WindingAngle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a frozen-label gap and edge flattening to the output window

We only use the consequences of (W10) and (W11) on the chosen input
band. The positive labels L are the negatives of R in Winding.md.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Real

def bandLow (d : ℝ) := 4-3*d/4
def bandHigh (d : ℝ) := 4-d/2

def band (C d : ℝ) : Set P :=
  {p | p.1 ∈ Icc (0:ℝ) (1/2) ∧ |p.2| ≤ heightBound C ∧
    energy p ∈ Icc (bandLow d) (bandHigh d)}

def W10 (L : P → ℝ) (C d c : ℝ) : Prop :=
  ∀ p ∈ band C d, ∀ q ∈ band C d, energy p = bandHigh d → energy q = bandLow d →
    c ≤ L q - L p

def W11 (F : P → P) (C d ε : ℝ) : Prop :=
  ∀ p ∈ band C d, ∃ j : ℤ, |(F p).2-j| ≤ ε

variable {F : ℕ → P → P} {L : ℕ → P → ℝ} {r : ℕ → ℝ} {a : ℕ → ℕ}
  {C d c ε : ℝ} {n : ℕ}

theorem Chain.in_band (H : Chain F L r a C) (hd : d ∈ Ioc (0:ℝ) 1) :
    ∃ b u : ℝ, 0 < b ∧ b < u ∧ u < 1 ∧ MapsTo (arc F n) (Icc b u) (band C d) ∧
      energy (arc F n b) = bandHigh d ∧ energy (arc F n u) = bandLow d := by
  obtain ⟨x,y,hx,hxy,hy,h₀,h₁,h⟩ := H.input n
  have hleft : arctan (bandHigh d) < angle (arc F n x) := by
    rw [angle,h₀,mul_zero,sub_zero,one_mul]
    exact (arctan_strictMono (show bandHigh d < 4 by unfold bandHigh; linarith [hd.1])).trans_le
      (cap_lower _)
  have hright : angle (arc F n y) < arctan (bandLow d) := by
    rw [angle,h₁,show (1:ℝ)-2*(1/2) = 0 by norm_num,zero_mul]
    exact arctan_pos.mpr (by unfold bandLow; linarith [hd.2])
  have hlevels : arctan (bandLow d) < arctan (bandHigh d) :=
    arctan_strictMono (by unfold bandLow bandHigh; linarith [hd.1])
  obtain ⟨b,u,hxb,hbu,huy,hb,hu,hm⟩ :=
    crossing hxy.le ((continuous_angle.comp (H.continuous n)).neg.continuousOn)
      (neg_le_neg hleft.le) (neg_lt_neg hlevels) (neg_le_neg hright.le)
  have hb' : angle (arc F n b) = arctan (bandHigh d) := neg_injective hb
  have hu' : angle (arc F n u) = arctan (bandLow d) := neg_injective hu
  have hxb' := hxb.lt_of_ne (fun e => hleft.ne (by rw [e,hb']))
  have huy' := huy.lt_of_ne (fun e => hright.ne (by rw [← e,hu']))
  refine ⟨b,u,hx.trans_lt hxb',hbu,huy'.trans_le hy,?_,by rw [energy,hb',tan_arctan],
    by rw [energy,hu',tan_arctan]⟩
  intro t ht
  obtain ⟨hxt,hyt⟩ := h t (Icc_subset_Icc hxb huy ht)
  exact ⟨hxt,hyt,energy_mem ⟨neg_le_neg_iff.mp (hm ht).2,neg_le_neg_iff.mp (hm ht).1⟩⟩

/-- A connected arc cannot jump between the thin horizontal strips
about different integer heights. -/
theorem fixed_height {f : ℝ → ℝ} {b u : ℝ} (hbu : b ≤ u) (hf : ContinuousOn f (Icc b u))
    (he : ε ≤ 1/100) (hk : ∀ t ∈ Icc b u, ∃ j : ℤ, |f t-j| ≤ ε) :
    ∃ j : ℤ, ∀ t ∈ Icc b u, |f t-j| ≤ ε := by
  obtain ⟨j,hj⟩ := hk b ⟨le_rfl,hbu⟩
  have near (t : ℝ) (ht : t ∈ Icc b u) (h : |f t-j| ≤ 1/2) : |f t-j| ≤ ε := by
    obtain ⟨k,hk'⟩ := hk t ht
    have hm : |(j:ℝ)-k| < 1 := by
      have ht' := abs_sub_le (j:ℝ) (f t) k
      rw [abs_sub_comm (j:ℝ) (f t)] at ht'
      linarith
    have hjk : j = k := sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hm))
    rwa [hjk]
  refine ⟨j,fun t ht => near t ht ?_⟩
  by_contra! hn
  obtain ⟨s,hs,hs'⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hbu) ht (hf.sub continuousOn_const).abs
      (show (1:ℝ)/2 ∈ Icc |f b-j| |f t-j| from ⟨by linarith,hn.le⟩)
  change |f s-j| = 1/2 at hs'
  linarith [near s hs hs'.le]

def output (F : ℕ → P → P) (n : ℕ) (j : Z) (t : ℝ) : P :=
  arc F (n+1) t - embed j

def window (ε : ℝ) : Set P := {p | p.1 ∈ Icc (1/100:ℝ) (99/100) ∧ |p.2| ≤ ε}

structure Passage (F : ℕ → P → P) (n : ℕ) (ε b u : ℝ) (j : Z) : Prop where
  left : 0 < b
  ordered : b < u
  right : u < 1
  maps : MapsTo (output F n j) (Icc b u) (window ε)
  start : (output F n j b).1 = 1/100
  stop : (output F n j u).1 = 99/100

theorem Step.span {G : P → P} {A B : P → ℝ} {h h' : ℝ} {N : ℕ} {p q : P} {j : ℤ}
    (H : Step G A B h h' N C) (hc : 2*C+3 ≤ c/h) (hg : c ≤ A q - A p)
    (hp : |(G p).2-j| ≤ 1/100) (hq : |(G q).2-j| ≤ 1/100) :
    (G p).1 + 2 ≤ (G q).1 := by
  have h₁ : 2*C+3 ≤ B (G q) - B (G p) := by
    rw [H.value,H.value,← sub_div]
    exact hc.trans (div_le_div_of_nonneg_right hg H.range.1.le)
  have hy : (G q).2 - (G p).2 ≤ 1 := by
    linarith only [(abs_le.mp hp).1,(abs_le.mp hq).2]
  have h₂ := (mul_le_mul_of_nonneg_left hy H.range'.1.le).trans
    ((mul_one _).le.trans H.range'.2)
  linarith only [h₁,h₂,(abs_le.mp (H.target (G q))).2,(abs_le.mp (H.target (G p))).1]

/-- The chosen subarc maps to a single translated signed chart.
The label gap needs to dominate the bounded two-endpoint errors. -/
theorem Chain.w12 (H : Chain F L r a C) (hd : d ∈ Ioc (0:ℝ) 1) (he : ε ≤ 1/100)
    (h₁ : W10 (L n) C d c) (h₂ : W11 (F n) C d ε) (hc : 2*C+3 ≤ c/r n) :
    ∃ b u j, Passage F n ε b u j := by
  obtain ⟨x,y,hx,hxy,hy,hm,h₀,h₁'⟩ := H.in_band (n := n) hd
  have hf := H.continuous (n+1)
  obtain ⟨j,hj⟩ := fixed_height hxy.le hf.snd.continuousOn he
    (fun t ht => h₂ _ (hm ht))
  have hxb := left_mem_Icc.mpr hxy.le
  have hyb := right_mem_Icc.mpr hxy.le
  have hspan : (arc F (n+1) x).1 + 2 ≤ (arc F (n+1) y).1 :=
    (H n).span hc (h₁ _ (hm hxb) _ (hm hyb) h₀ h₁') ((hj x hxb).trans he) ((hj y hyb).trans he)
  let m := ⌈(arc F (n+1) x).1⌉
  have h₃ : (arc F (n+1) x).1 - m ≤ 1/100 := by
    have : (arc F (n+1) x).1 ≤ m := Int.le_ceil _
    linarith
  have h₄ : 99/100 ≤ (arc F (n+1) y).1 - m := by
    have : (m:ℝ) < (arc F (n+1) x).1 + 1 := Int.ceil_lt_add_one _
    linarith
  obtain ⟨b,u,hxb',hbu,huy,hb,hu,h⟩ := crossing hxy.le
    (hf.fst.sub continuous_const).continuousOn h₃ (by norm_num) h₄
  refine ⟨b,u,(m,j),hx.trans_le hxb',hbu,huy.trans_lt hy,?_,hb,hu⟩
  intro t ht
  exact ⟨h ht,hj t (Icc_subset_Icc hxb' huy ht)⟩

namespace Passage

variable {b u : ℝ} {j : Z} (H : Passage F n ε b u j)
include H

theorem interior : Icc b u ⊆ Ioo (0:ℝ) 1 :=
  fun _ ht => ⟨H.left.trans_le ht.1,ht.2.trans_lt H.right⟩

theorem edges (he : ε ≤ 1/100) :
    8 ≤ energy (output F n j b) ∧ energy (output F n j u) ≤ -8 := by
  have hl := energy_edges ((H.maps (left_mem_Icc.mpr H.ordered.le)).2.trans he)
  have hr := energy_edges ((H.maps (right_mem_Icc.mpr H.ordered.le)).2.trans he)
  refine ⟨?_,?_⟩
  · simpa only [← H.start, Prod.mk.eta] using hl.1
  · simpa only [← H.stop, Prod.mk.eta] using hr.2

theorem small (he : ε ≤ 1/100) {t : ℝ} (ht : t ∈ Icc b u) :
    |coupling (output F n j t).2| ≤ 4*ε :=
  coupling_small (H.maps ht).2 he

end Passage

end CriticalAMO.Winding
