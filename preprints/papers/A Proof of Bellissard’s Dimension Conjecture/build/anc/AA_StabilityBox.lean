module

public import AA_TwoPoint
public import AA_HalfMaximum
public import AA_RealUpper
import Mathlib.Tactic.Linarith

/-! # A compact interior rectangle with uniform strict contraction -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Complex
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise

def core (h Y : ℝ) : Set ℂ := {z | z.re ∈ Icc 0 h ∧ z.im ∈ Icc (-Y) Y}
def box (h Y : ℝ) : Set ℂ := {z | z.re ∈ Icc (-h) (2*h) ∧ z.im ∈ Icc (-Y-1) (Y+1)}
def inside (h Y : ℝ) : Set ℂ := {z | z.re ∈ Ioo (-h) (2*h) ∧ z.im ∈ Ioo (-Y-1) (Y+1)}

variable {h Y : ℝ}

theorem compact_core (h Y : ℝ) : IsCompact (core h Y) :=
  equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem compact_box (h Y : ℝ) : IsCompact (box h Y) :=
  equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

theorem open_inside (h Y : ℝ) : IsOpen (inside h Y) :=
  (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)

theorem convex_inside (h Y : ℝ) : Convex ℝ (inside h Y) :=
  ((convex_halfSpace_gt reLm.isLinear (-h)).inter (convex_halfSpace_lt reLm.isLinear (2*h))).inter
    ((convex_halfSpace_gt imLm.isLinear (-Y-1)).inter (convex_halfSpace_lt imLm.isLinear (Y+1)))

theorem core_inside (hh : 0 < h) (Y : ℝ) : core h Y ⊆ inside h Y := by
  rintro z ⟨⟨h₁,h₂⟩,h₃,h₄⟩
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem inside_box (h Y : ℝ) : inside h Y ⊆ box h Y :=
  fun _ hz => ⟨Ioo_subset_Icc_self hz.1,Ioo_subset_Icc_self hz.2⟩

theorem zero_core (hh : 0 < h) (hy : 0 < Y) : 0 ∈ core h Y := by
  simp [core,hh.le,hy.le]

theorem step_core (hh : 0 < h) (hy : 0 < Y) : (h:ℂ) ∈ core h Y := by
  simp [core,hh.le,hy.le]

theorem contract (hh : 0 < h) (hy : 0 < Y) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ C : ℂ → Mat, ∀ m : ℝ, 0 < m →
      Differentiable ℂ C → (∀ z ∈ box h Y, ‖C z‖ ≤ m) →
      ‖C 0 + C h‖ ≤ m → ∀ z ∈ core h Y, ‖C z‖ ≤ κ*m := by
  obtain ⟨κ,h₁,h₂,hκ⟩ := two_point (open_inside h Y) (convex_inside h Y).isPreconnected
    (compact_core h Y) (core_inside hh Y)
    (core_inside hh Y (zero_core hh hy)) (core_inside hh Y (step_core hh hy))
  refine ⟨κ,h₁,h₂,fun C m hm hd hc he z hz => ?_⟩
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  apply hκ (fun w => C w i j) m hm _ (fun w hw =>
    (Matrix.norm_apply_le_norm _).trans (hc _ (inside_box _ _ hw))) _ _ hz
  · intro w _
    exact (differentiableAt_pi.mp (differentiableAt_pi.mp (hd w) i) j).differentiableWithinAt
  · exact (Matrix.norm_apply_le_norm (C 0 + C h) (i:=i) (j:=j)).trans he

end CriticalAMO.Stability
