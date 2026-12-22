module

public import AA_StabilityBox

/-! # Control of the outer rectangle by one horizontal recurrence and two ends -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set Complex
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

def BoundedEnds (X : ℂ → Mat) : Prop :=
  ∃ R B : ℝ, ∀ z : ℂ, R ≤ |z.im| → ‖X z‖ ≤ B

structure Ends (h Y : ℝ) (X : ℂ → Mat) : Prop where
  hol : ∀ z : ℂ, Y ≤ |z.im| → AnalyticAt ℂ X z
  period : ∀ z : ℂ, Y ≤ |z.im| → ∀ i j, ‖X (z+h) i j‖ = ‖X z i j‖
  bound : BoundedEnds X

variable {h Y m D : ℝ} {X C : ℂ → Mat}

theorem Ends.max (a : Ends h Y X) (hh : 0 < h) (hy : 0 < Y)
    (hm : 0 ≤ m) (hs : ∀ z : ℂ, z.re ∈ Icc 0 h → |z.im| = Y → ‖X z‖ ≤ m) :
    ∀ z : ℂ, Y ≤ |z.im| → ‖X z‖ ≤ m := by
  obtain ⟨R,B,hB⟩ := a.bound
  intro z hz
  rw [Matrix.norm_le_iff hm]
  intro i j
  have hd (w : ℂ) (hw : Y ≤ |w.im|) : AnalyticAt ℂ (fun t => X t i j) w :=
    (analyticAt_pi_iff (f := fun j t => X t i j)).mp
      ((analyticAt_pi_iff (f := fun i t => X t i)).mp (a.hol _ hw) i) j
  have hb (w : ℂ) (hw : R ≤ |w.im|) : ‖X w i j‖ ≤ B :=
    (Matrix.norm_apply_le_norm _).trans (hB w hw)
  rcases le_abs.mp hz with ht|ht
  · exact top_bound (f := fun w => X w i j) (Y := Y) hh
      (fun w hw => hd w (hw.trans (le_abs_self _)))
      (fun w hw => a.period _ (hw.trans (le_abs_self _)) i j)
      ⟨R,B,fun w hw => hb w (hw.trans (le_abs_self _))⟩
      (fun w hw he => (Matrix.norm_apply_le_norm _).trans
        (hs _ hw (by rw [he,abs_of_pos hy]))) z ht
  · exact bottom_bound (f := fun w => X w i j) (Y := -Y) hh
      (fun w hw => hd w ((le_neg.mp hw).trans (neg_le_abs _)))
      (fun w hw => a.period _ ((le_neg.mp hw).trans (neg_le_abs _)) i j)
      ⟨-R,B,fun w hw => hb w ((le_neg.mp hw).trans (neg_le_abs _))⟩
      (fun w hw he => (Matrix.norm_apply_le_norm _).trans
        (hs _ hw (by rw [he,abs_neg,abs_of_pos hy]))) z (le_neg.mpr ht)

/-- The second condition is the two-point constraint, not a
normalization at every point of a side of the rectangle. -/
structure Comparison (h Y : ℝ) (C : ℂ → Mat) (D : ℝ) : Prop where
  entire : Differentiable ℂ C
  anchor : ‖C 0 + C h‖ ≤ D
  move : ∀ z ∈ box h Y, z+h ∈ box h Y → |‖C (z+h)‖ - ‖C z‖| ≤ D
  edge : ∃ X, Ends h Y X ∧ ∀ z ∈ box h Y, Y ≤ |z.im| → ‖C z - X z‖ ≤ D

theorem Comparison.rim (a : Comparison h Y C D) (hh : 0 < h) (hy : 0 < Y)
    (hm : ∀ z ∈ core h Y, ‖C z‖ ≤ m) :
    ∀ z ∈ box h Y, ‖C z‖ ≤ m + 2*D := by
  have hD := (norm_nonneg _).trans a.anchor
  have h₀ := (norm_nonneg _).trans (hm _ (zero_core hh hy))
  obtain ⟨X,hX,he⟩ := a.edge
  intro z hz
  by_cases hb : Y ≤ |z.im|
  · have hmax : ‖X z‖ ≤ m + D := by
      apply hX.max hh hy (add_nonneg h₀ hD) _ z hb
      intro w hw hw'
      have hc : w ∈ core h Y := ⟨hw,abs_le.mp hw'.le⟩
      have ht := he w (inside_box _ _ (core_inside hh _ hc)) hw'.ge
      linarith [(abs_le.mp (abs_norm_sub_norm_le (C w) (X w))).1,hm _ hc]
    linarith [he _ hz hb,(abs_le.mp (abs_norm_sub_norm_le (C z) (X z))).2]
  have hi := abs_le.mp (le_of_not_ge hb)
  have hr := hz.1
  by_cases hx : z.re < 0
  · have hc : z+h ∈ core h Y := by
      simp only [core,mem_ofPred_eq,mem_Icc,add_re,ofReal_re,add_im,ofReal_im,add_zero]
      exact ⟨⟨by linarith [hr.1],by linarith⟩,hi⟩
    have h := a.move _ hz (inside_box _ _ (core_inside hh _ hc))
    linarith [(abs_le.mp h).1,hm _ hc]
  by_cases hx' : z.re ≤ h
  · linarith [hm z ⟨⟨not_lt.mp hx,hx'⟩,hi⟩]
  have hc : z-h ∈ core h Y := by
    simp only [core,mem_ofPred_eq,mem_Icc,sub_re,ofReal_re,sub_im,ofReal_im,sub_zero]
    exact ⟨⟨by linarith,by linarith [hr.2]⟩,hi⟩
  have h := a.move _ (inside_box _ _ (core_inside hh _ hc)) (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at h
  linarith [(abs_le.mp h).2,hm _ hc]

theorem estimate (hh : 0 < h) (hy : 0 < Y) :
    ∃ B : ℝ, 0 < B ∧ ∀ C D, Comparison h Y C D →
      ∀ z ∈ box h Y, ‖C z‖ ≤ B*D := by
  obtain ⟨κ,hκ,hκ',he⟩ := contract hh hy
  refine ⟨2/(1-κ),by exact div_pos two_pos (sub_pos.mpr hκ'),fun C D a z hz => ?_⟩
  obtain ⟨w,hw,hm⟩ := (compact_box h Y).exists_isMaxOn ⟨z,hz⟩ a.entire.continuous.norm.continuousOn
  have hD := (norm_nonneg _).trans a.anchor
  apply (show ‖C z‖ ≤ ‖C w‖ from hm hz).trans
  rw [div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr hκ')]
  by_cases h : D < ‖C w‖
  · have ht := he C _ (hD.trans_lt h) a.entire (fun _ hv => hm hv) (a.anchor.trans h.le)
    linarith [a.rim hh hy ht _ hw]
  nlinarith [norm_nonneg (C w)]

end CriticalAMO.Stability
