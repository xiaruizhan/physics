module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! # A maximum principle for a periodic norm in a half-plane

No periodicity of the function itself is needed, nor any specified
limit at infinity. The only estimate on the tail may depend on f. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Complex Set Filter Metric
open scoped Topology

variable {h Y B : ℝ} {f : ℂ → ℂ}

theorem period_representative (hh : 0 < h)
    (hp : ∀ z : ℂ, Y ≤ z.im → ‖f (z+h)‖ = ‖f z‖)
    (z : ℂ) (hz : Y ≤ z.im) :
    ∃ w : ℂ, w.re ∈ Icc 0 h ∧ w.im = z.im ∧ ‖f w‖ = ‖f z‖ := by
  have hp' : Function.Periodic (fun t : ℝ => ‖f (z + t)‖) h := by
    intro t
    simp only [ofReal_add, ← add_assoc]
    exact hp (z+t) (by simpa)
  obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ico hh z.re 0
  rw [zero_add] at hn
  refine ⟨z + (↑(n • h) : ℂ),by simpa using (show z.re + n • h ∈ Icc 0 h from ⟨hn.1,hn.2.le⟩),
    by simp, by simpa using hp'.zsmul_eq n⟩

theorem bounded_top (hh : 0 < h)
    (ha : ∀ z : ℂ, Y ≤ z.im → AnalyticAt ℂ f z)
    (hp : ∀ z : ℂ, Y ≤ z.im → ‖f (z+h)‖ = ‖f z‖)
    (hb : ∃ R C : ℝ, ∀ z : ℂ, R ≤ z.im → ‖f z‖ ≤ C) :
    ∃ C : ℝ, ∀ z : ℂ, Y ≤ z.im → ‖f z‖ ≤ C := by
  obtain ⟨R,C,hC⟩ := hb
  let K := Icc 0 h ×ℂ Icc Y R
  have hc : IsCompact K := isCompact_iff_isClosed_bounded.mpr
    ⟨isClosed_Icc.reProdIm isClosed_Icc, (isBounded_Icc 0 h).reProdIm (isBounded_Icc Y R)⟩
  have hf : ContinuousOn f K := fun z hz => (ha z hz.2.1).continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn hf
  refine ⟨max C D, fun z hz => ?_⟩
  rcases le_total R z.im with hz'|hz'
  · exact (hC z hz').trans (le_max_left _ _)
  obtain ⟨w,hw,him,he⟩ := period_representative hh hp z hz
  rw [← he]
  exact (hD w ⟨hw,show w.im ∈ Icc Y R by rw [him]; exact ⟨hz,hz'⟩⟩).trans (le_max_right _ _)

theorem top_bound (hh : 0 < h)
    (ha : ∀ z : ℂ, Y ≤ z.im → AnalyticAt ℂ f z)
    (hp : ∀ z : ℂ, Y ≤ z.im → ‖f (z+h)‖ = ‖f z‖)
    (hb : ∃ R C : ℝ, ∀ z : ℂ, R ≤ z.im → ‖f z‖ ≤ C)
    (hs : ∀ z : ℂ, z.re ∈ Icc 0 h → z.im = Y → ‖f z‖ ≤ B) :
    ∀ z : ℂ, Y ≤ z.im → ‖f z‖ ≤ B := by
  obtain ⟨C,hC⟩ := bounded_top hh ha hp hb
  let T := fun z : ℂ => (z + Y)*I
  let g := f ∘ T
  have ht (z : ℂ) : (T z).im = z.re + Y := by simp [T]
  have hd (z : ℂ) (hz : 0 ≤ z.re) : DifferentiableAt ℂ g z :=
    (ha (T z) (by rw [ht]; linarith)).differentiableAt.comp z (by unfold T; fun_prop)
  have hg (z : ℂ) (hz : 0 ≤ z.re) : ‖g z‖ ≤ C := hC (T z) (by rw [ht]; linarith)
  have hc : DiffContOnCl ℂ g {z | 0 < z.re} := by
    refine ⟨fun z hz => (hd z (le_of_lt hz)).differentiableWithinAt,?_⟩
    rw [closure_setOfPred_lt_re]
    exact fun z hz => (hd z hz).continuousAt.continuousWithinAt
  intro z hz
  let z₀ := -z*I - Y
  have hz₀ : 0 ≤ z₀.re := by simp [z₀,sub_nonneg,hz]
  have he : g z₀ = f z := by
    simp [g,T,z₀,mul_assoc]
  rw [← he]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real hc ?_ ?_ ?_ hz₀
  · refine ⟨0, by norm_num, 0, .of_bound C ?_⟩
    refine eventually_inf_principal.mpr (Eventually.of_forall fun w hw => ?_)
    simpa using hg w (le_of_lt hw)
  · refine ⟨C,eventually_map.mpr ?_⟩
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using hg x (by simpa)
  · intro x
    have hT : (T (x*I)).im = Y := by simp [ht]
    obtain ⟨w,hw,him,he⟩ := period_representative hh hp _ hT.ge
    exact he ▸ hs w hw (him.trans hT)

/-- Reflection about the midpoint of the fundamental interval reduces
the lower half-plane to the same estimate without changing the window. -/
theorem bottom_bound (hh : 0 < h)
    (ha : ∀ z : ℂ, z.im ≤ Y → AnalyticAt ℂ f z)
    (hp : ∀ z : ℂ, z.im ≤ Y → ‖f (z+h)‖ = ‖f z‖)
    (hb : ∃ R C : ℝ, ∀ z : ℂ, z.im ≤ R → ‖f z‖ ≤ C)
    (hs : ∀ z : ℂ, z.re ∈ Icc 0 h → z.im = Y → ‖f z‖ ≤ B) :
    ∀ z : ℂ, z.im ≤ Y → ‖f z‖ ≤ B := by
  let T := fun z : ℂ => h - z
  have hi (z : ℂ) : (T z).im = -z.im := by simp [T]
  have hre (z : ℂ) : (T z).re = h - z.re := by simp [T]
  intro z hz
  have he : (f ∘ T) (T z) = f z := by simp [T]
  rw [← he]
  refine top_bound (f:=f ∘ T) (Y:=-Y) hh ?_ ?_ ?_ ?_ _ (by rw [hi]; linarith)
  · intro w hw
    exact (ha (T w) (by rw [hi]; linarith)).comp (by unfold T; fun_prop)
  · intro w hw
    change ‖f (T (w+h))‖ = ‖f (T w)‖
    rw [show T (w+h) = -w by unfold T; ring,show T w = -w + h by unfold T; ring]
    exact (hp (-w) (by rw [neg_im]; linarith)).symm
  · obtain ⟨R,C,hC⟩ := hb
    exact ⟨-R,C,fun w hw => hC (T w) (by rw [hi]; linarith)⟩
  · intro w hw hwy
    exact hs (T w) (by rw [hre]; constructor <;> linarith [hw.1,hw.2])
      (by rw [hi]; linarith)

end CriticalAMO.Stability
