module

public import AA_SmoothSeam
public import AA_CappedAtlas
public import AA_CircleShear
import Mathlib.Tactic.Linarith

/-! # Sealing the two ends of a smooth cylinder frame

The two right corrections are supported on disjoint open end disks.  The
result agrees exactly with the given analytic end frames on smaller disks.
This yields the capped section dichotomy without assuming any global
holomorphic trivialization.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Matrix Filter Set
open Tangent (Mat)
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {h r R S δ : ℝ} {M U V : ℂ → Mat} {p : Pole} {z : ℂ}

theorem EndFrame.restrict (hU : EndFrame p h R M U) (hr : r ≤ R) :
    EndFrame p h r M U where
  analytic z hz := hU.analytic z (hz.trans_le hr)
  det z hz := hU.det z (hz.trans_le hr)
  shift z hz := hU.shift z (hz.trans_le hr)

namespace Frame
variable (F : Frame h M)

/-- Output of closing a seam on a punctured disk. -/
structure Correction (p : Pole) (U : ℂ → Mat) (r : ℝ) where
  L : ℂ → Mat
  smooth : ∀ t, t ≠ 0 → ContDiffAt ℝ ∞ L t
  det : ∀ t, t ≠ 0 → (L t).det = 1
  near : ∀ z, ‖p.phase h z‖ < r/4 → F.E z * L (p.phase h z) = U z
  far : ∀ t, r ≤ ‖t‖ → L t = 1

theorem Correction.comp_smooth (C : F.Correction p U r) :
    ContDiff ℝ ∞ (fun z => C.L (p.phase h z)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  exact (C.smooth _ (p.phase_ne h z)).comp z (f := p.phase h)
    ((p.phase_analytic h z).contDiffAt.restrict_scalars ℝ)

def glue (hh : h ≠ 0) (A : F.Correction .zero U r) (B : F.Correction .infinity V r) :
    Frame h M where
  E z := F.E z * A.L (project h z) * B.L (project h z)⁻¹
  smooth := smooth_mul (smooth_mul F.smooth (A.comp_smooth F)) (B.comp_smooth F)
  unimodular z := by
    rw [det_mul,det_mul,F.unimodular,A.det _ (project_ne _ _),B.det _ (inv_ne_zero
      (project_ne _ _)),one_mul,one_mul]
  shift z := by
    simp only [F.shift,project_shift hh,mul_assoc]

private theorem separated (hr : r ≤ 1) {t : ℂ} (ht : t ≠ 0) (hs : ‖t‖ < r/4) :
    r ≤ ‖t⁻¹‖ := by
  rw [norm_inv]
  exact hr.trans ((one_le_inv₀ (norm_pos_iff.mpr ht)).mpr (by linarith))

variable (A : F.Correction .zero U r) (B : F.Correction .infinity V r)

theorem glue_zero (hh : h ≠ 0) (hr : r ≤ 1) (hz : ‖project h z‖ < r/4) :
    (F.glue hh A B).E z = U z := by
  change F.E z * A.L (project h z) * B.L (project h z)⁻¹ = U z
  rw [B.far _ (separated hr (project_ne _ _) hz),mul_one]
  exact A.near z hz

theorem glue_infinity (hh : h ≠ 0) (hr : r ≤ 1) (hz : ‖(project h z)⁻¹‖ < r/4) :
    (F.glue hh A B).E z = V z := by
  have hfar := separated hr (inv_ne_zero (project_ne h z)) hz
  rw [inv_inv] at hfar
  change F.E z * A.L (project h z) * B.L (project h z)⁻¹ = V z
  rw [A.far _ hfar,mul_one]
  exact B.near z hz

private theorem analytic_of_agreement (hU : EndFrame p h R M U)
    (hδR : δ ≤ R) (he : ∀ w, ‖p.phase h w‖ < δ → F.E w = U w)
    (hz : ‖p.phase h z‖ < δ) : AnalyticAt ℂ F.E z := by
  apply (hU.analytic z (hz.trans_le hδR)).congr
  filter_upwards [(p.phase_analytic h z).continuousAt.norm.eventually_lt
    continuousAt_const hz] with w hw
  exact (he w hw).symm

theorem holomorphic_of_ends (hU : EndFrame .zero h R M U)
    (hV : EndFrame .infinity h S M V)
    (hδ : 0 < δ) (hδR : δ ≤ R) (hδS : δ ≤ S)
    (hu : ∀ w, ‖project h w‖ < δ → F.E w = U w)
    (hv : ∀ w, ‖(project h w)⁻¹‖ < δ → F.E w = V w) :
    F.EndHolomorphic (δ/2) (2*δ⁻¹) := by
  intro z hz
  rcases hz with hz|hz
  · rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
    exact F.analytic_of_agreement hU hδR hu hz
  · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hz
    refine F.analytic_of_agreement hV hδS hv ?_
    rw [Pole.phase_infinity,norm_inv]
    exact (inv_lt_comm₀ (norm_pos_iff.mpr (project_ne h z)) hδ).mpr hz

end Frame

/-- The smooth frame remembers the end bases, not just their domains
of holomorphy. Thus the orders in the capped chart are in the prescribed
end coordinates. -/
structure Sealed (h : ℝ) (M U V : ℂ → Mat) where
  F : Frame h M
  δ : ℝ
  pos : 0 < δ
  top : ∀ z, ‖project h z‖ < δ → F.E z = U z
  bot : ∀ z, ‖(project h z)⁻¹‖ < δ → F.E z = V z
  ends : F.EndHolomorphic (δ/2) (2*δ⁻¹)

def Frame.seal (F : Frame h M) (hh : h ≠ 0) (hr : 0 < r) (hr' : r ≤ 1)
    (hU : EndFrame .zero h r M U) (hV : EndFrame .infinity h r M V)
    (A : F.Correction .zero U r) (B : F.Correction .infinity V r) :
    Sealed h M U V where
  F := F.glue hh A B
  δ := r/4
  pos := by positivity
  top := fun _ => F.glue_zero A B hh hr'
  bot := fun _ => F.glue_infinity A B hh hr'
  ends := (F.glue hh A B).holomorphic_of_ends hU hV (δ := r/4) (by positivity)
    (by linarith) (by linarith) (fun _ => F.glue_zero A B hh hr')
    (fun _ => F.glue_infinity A B hh hr')

namespace Sealed
open FrameSection
variable (D : Sealed h M U V)

def atlas : Atlas := D.F.capped (D.δ/2) (2*D.δ⁻¹)

theorem smooth (hh : h ≠ 0) (hm : Differentiable ℂ M) :
    CriticalAMO.Frame.SmoothAtlas D.atlas :=
  D.F.capped_smooth hh hm (half_pos D.pos) (mul_pos two_pos (inv_pos.mpr D.pos)) D.ends

theorem dichotomy (hh : h ≠ 0) (hm : Differentiable ℂ M) :
    CriticalAMO.Frame.HasVanishingSection D.atlas ∨ CriticalAMO.Frame.Framed D.atlas :=
  (D.smooth hh hm).dichotomy

theorem analytic_zero {v : ℂ → Vec} (hv : Regular D.atlas v) : AnalyticAt ℂ v 0 :=
  D.F.analytic_on_cap (r := D.δ/2) (R := 2*D.δ⁻¹) hv
    (Or.inl (by rw [norm_zero]; exact (half_pos D.pos).le))

theorem analytic_pullback (hh : h ≠ 0) (hm : Differentiable ℂ M)
    {v : ℂ → Vec} (hv : Regular D.atlas v) (z : ℂ) :
    AnalyticAt ℂ (D.F.pullback v) z :=
  D.F.capped_pullback hh hm (half_pos D.pos) (mul_pos two_pos (inv_pos.mpr D.pos)) D.ends hv z

theorem pullback_top (v : ℂ → Vec) (hz : ‖project h z‖ < D.δ) :
    D.F.pullback v z = U z *ᵥ v (project h z) := by
  rw [Frame.pullback,D.top z hz]

theorem pullback_bot (v : ℂ → Vec) (hz : ‖(project h z)⁻¹‖ < D.δ) :
    D.F.pullback v z = V z *ᵥ v (project h z) := by
  rw [Frame.pullback,D.bot z hz]

end Sealed

theorem Frame.correction_exists (F : Frame h M) (hh : h ≠ 0)
    (hr : 0 < r) (hU : EndFrame p h r M U) :
    Nonempty (F.Correction p U r) := by
  obtain ⟨L,hL,hd,hnear,hfar⟩ := close_seam (G := F.seam p U) r hr
    (fun _ => F.seam_smooth hh hU) (fun _ => F.seam_det hh hU)
  refine ⟨⟨L,hL,hd,?_,hfar⟩⟩
  intro z hz
  rw [hnear _ (p.phase_ne h z) hz]
  exact F.seam_mul hh hU (by linarith)

theorem seal_of_frame (hh : h ≠ 0) (F : Frame h M) (hR : 0 < R) (hS : 0 < S)
    (hU : EndFrame .zero h R M U) (hV : EndFrame .infinity h S M V) :
    Nonempty (Sealed h M U V) := by
  let r := min 1 (min R S)
  have hr : 0 < r := lt_min one_pos (lt_min hR hS)
  have hr' : r ≤ 1 := min_le_left _ _
  have hU' := hU.restrict (show r ≤ R from (min_le_right _ _).trans (min_le_left _ _))
  have hV' := hV.restrict (show r ≤ S from (min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨A⟩ := F.correction_exists hh hr hU'
  obtain ⟨B⟩ := F.correction_exists hh hr hV'
  exact ⟨F.seal hh hr hr' hU' hV' A B⟩

/-- A single unimodular end solution already forces the entire
transfer to have determinant one everywhere. -/
theorem EndFrame.transfer_det (hU : EndFrame p h R M U) (hh : h ≠ 0)
    (hm : Differentiable ℂ M) (hR : 0 < R) (z : ℂ) : (M z).det = 1 := by
  have hd : AnalyticOnNhd ℂ (fun w => (M w).det) univ := by
    intro w _
    have he (i j) := (entire_iff.mp hm i j).analyticAt w
    simp only [det_fin_two]
    exact ((he 0 0).mul (he 1 1)).sub ((he 0 1).mul (he 1 0))
  let a : ℂ := (R/2 : ℝ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (half_pos hR).ne'
  let y := p.branch h a a
  have hy : ‖p.phase h y‖ < R := by
    rw [show p.phase h y = a from p.phase_branch hh ha ha]
    exact (Complex.norm_real _).trans_lt (by
      rw [Real.norm_eq_abs,abs_of_pos (half_pos hR)]; exact half_lt_self hR)
  have he : (fun w => (M w).det) =ᶠ[𝓝 y] (fun _ => 1) := by
    filter_upwards [(p.phase_analytic h y).continuousAt.norm.eventually_lt
      continuousAt_const hy] with w hw
    have hx := hU.det (w+h) (by rwa [p.phase_shift hh])
    rw [hU.shift w hw,det_mul,hU.det w hw,mul_one] at hx
    exact hx
  exact congrFun (hd.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he) z

theorem sealed_exists (hh : 0 < h) (hm : Differentiable ℂ M) (hR : 0 < R) (hS : 0 < S)
    (hU : EndFrame .zero h R M U) (hV : EndFrame .infinity h S M V) :
    Nonempty (Sealed h M U V) := by
  obtain ⟨F⟩ := frame_exists_of_entire hh hm (hU.transfer_det hh.ne' hm hR)
  exact seal_of_frame hh.ne' F hR hS hU hV

/-- From the two local bases to the capped section dichotomy. -/
theorem sealed_dichotomy (hh : 0 < h) (hm : Differentiable ℂ M)
    (hR : 0 < R) (hS : 0 < S)
    (hU : EndFrame .zero h R M U) (hV : EndFrame .infinity h S M V) :
    ∃ D : Sealed h M U V, CriticalAMO.Frame.HasVanishingSection D.atlas ∨
      CriticalAMO.Frame.Framed D.atlas := by
  obtain ⟨D⟩ := sealed_exists hh hm hR hS hU hV
  exact ⟨D,D.dichotomy hh.ne' hm⟩

end CriticalAMO.SmoothCylinder
