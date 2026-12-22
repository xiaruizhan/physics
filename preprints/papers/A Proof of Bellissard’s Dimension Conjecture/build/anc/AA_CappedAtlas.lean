module

public import AA_SmoothCylinder
public import AA_FrameConnection
import Mathlib.Tactic.Linarith

/-! # Capping a smooth cylinder frame (Frame §§1–2)

If the smooth frame on the logarithmic cover is holomorphic on both end
collars, it is already a holomorphic chart there.  We use the identity
as change of frame on each cap and the lifted frame on the open annulus.
This gives a smooth atlas and allows the regular sections of the capped
bundle to be pulled back to solutions on the cover.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Matrix Filter Set FrameSection
open Tangent (Mat)
open scoped Topology ContDiff Matrix.Norms.Elementwise

variable {h r R : ℝ} {M : ℂ → Mat} {a b : ℂ}

def inCap (r R : ℝ) (a : ℂ) : Prop := ‖a‖ ≤ r ∨ R ≤ ‖a‖

def inCollar (r R : ℝ) (a : ℂ) : Prop := ‖a‖ < 2*r ∨ R/2 < ‖a‖

theorem inCap.eventually_collar (ha : inCap r R a) (hr : 0 < r) (hR : 0 < R) :
    ∀ᶠ b in 𝓝 a, inCollar r R b := by
  have hn : ContinuousAt (fun w : ℂ => ‖w‖) a := continuous_norm.continuousAt
  rcases ha with ha|ha
  · exact (hn.eventually_lt continuousAt_const (show ‖a‖ < 2*r by linarith)).mono
      fun _ hw => Or.inl hw
  · exact (continuousAt_const.eventually_lt hn (show R/2 < ‖a‖ by linarith)).mono
      fun _ hw => Or.inr hw

theorem eventually_off_cap (ha : ¬ inCap r R a) : ∀ᶠ b in 𝓝 a, ¬ inCap r R b := by
  simp only [inCap,not_or,not_le] at ha ⊢
  have hn : ContinuousAt (fun w : ℂ => ‖w‖) a := continuous_norm.continuousAt
  exact (continuousAt_const.eventually_lt hn ha.1).and (hn.eventually_lt continuousAt_const ha.2)

theorem off_cap_ne (ha : ¬ inCap r R a) (hr : 0 < r) : a ≠ 0 :=
  norm_pos_iff.mp (hr.trans (lt_of_not_ge fun he => ha (.inl he)))

theorem analytic_inv {A : ℂ → Mat} (hA : AnalyticAt ℂ A a) (hd : ∀ z, (A z).det = 1) :
    AnalyticAt ℂ (fun w => (A w)⁻¹) a := by
  have h (i j : Fin 2) : AnalyticAt ℂ (fun z => A z i j) a :=
    (analyticAt_pi_iff (f := fun j z => A z i j)).mp
      ((analyticAt_pi_iff (f := fun i z => A z i)).mp hA i) j
  apply AnalyticAt.pi (f := fun i z => (A z)⁻¹ i)
  intro i
  apply AnalyticAt.pi (f := fun j z => (A z)⁻¹ i j)
  intro j
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def,hd,adjugate_fin_two]
  exacts [h 1 1, (h 0 1).neg, (h 1 0).neg, h 0 0]

namespace Frame
variable (F : Frame h M)

def EndHolomorphic (r R : ℝ) : Prop :=
  ∀ z, inCollar r R (project h z) → AnalyticAt ℂ F.E z

def cappedChart (r R : ℝ) (a : ℂ) : ℂ → Mat := by
  classical
  exact if inCap r R a then fun _ => 1 else F.chart a

theorem cap_eq (ha : inCap r R a) : F.cappedChart r R a = fun _ => 1 := by
  simp [cappedChart,ha]

theorem annulus_eq (ha : ¬ inCap r R a) : F.cappedChart r R a = F.chart a := by
  simp [cappedChart,ha]

theorem capped_det (r R : ℝ) (a w : ℂ) : (F.cappedChart r R a w).det = 1 := by
  by_cases ha : inCap r R a
  · rw [F.cap_eq ha,det_one]
  · rw [F.annulus_eq ha,F.chart_det]

def capped (r R : ℝ) : Atlas where
  B := F.cappedChart r R
  invert a := .of_forall fun w => by rw [F.capped_det]; exact one_ne_zero

theorem chart_analytic (hh : h ≠ 0) (he : F.EndHolomorphic r R) (ha : a ≠ 0)
    (hc : inCollar r R a) : AnalyticAt ℂ (F.chart a) a :=
  (he (sheet h a a) (by rwa [project_sheet hh ha ha])).fun_comp (sheet_analytic h ha)

theorem capped_transition (hh : h ≠ 0) (hm : Differentiable ℂ M)
    (hr : 0 < r) (hR : 0 < R) (he : F.EndHolomorphic r R) (a : ℂ) :
    ∀ᶠ b in 𝓝 a, ∃ H : ℂ → Mat, AnalyticAt ℂ H b ∧
      ∀ᶠ w in 𝓝 b, F.cappedChart r R a w = H w * F.cappedChart r R b w := by
  by_cases ha : inCap r R a
  · filter_upwards [ha.eventually_collar hr hR] with b hb
    rw [F.cap_eq ha]
    by_cases hb' : inCap r R b
    · rw [F.cap_eq hb']
      exact ⟨fun _ => 1,analyticAt_const,.of_forall fun _ => (one_mul _).symm⟩
    · rw [F.annulus_eq hb']
      have hg := F.chart_analytic hh he (off_cap_ne hb' hr) hb
      refine ⟨fun w => (F.chart b w)⁻¹,analytic_inv hg (F.chart_det b),.of_forall fun w => ?_⟩
      exact (nonsing_inv_mul _ (show IsUnit (F.chart b w).det by simp)).symm
  · filter_upwards [eventually_off_cap ha, F.chart_transition hh hm (off_cap_ne ha hr)]
      with b hb h
    obtain ⟨H,hH,-,h⟩ := h
    rw [F.annulus_eq ha,F.annulus_eq hb]
    exact ⟨H,hH,h⟩

theorem capped_smooth (hh : h ≠ 0) (hm : Differentiable ℂ M)
    (hr : 0 < r) (hR : 0 < R) (he : F.EndHolomorphic r R) :
    CriticalAMO.Frame.SmoothAtlas (F.capped r R) where
  vol a := .of_forall (F.capped_det r R a)
  smooth a := by
    change ContDiffAt ℝ 1 (F.cappedChart r R a) a
    by_cases ha : inCap r R a
    · rw [F.cap_eq ha]
      exact contDiffAt_const
    · rw [F.annulus_eq ha]
      exact (F.chart_smooth (off_cap_ne ha hr)).of_le (by simp)
  change := F.capped_transition hh hm hr hR he
  far := by
    refine ⟨R,hR,fun z hz => .of_forall fun w => ?_⟩
    change F.cappedChart r R z w = 1
    rw [F.cap_eq (Or.inr hz.le : inCap r R z)]

theorem capped_dichotomy (hh : h ≠ 0) (hm : Differentiable ℂ M)
    (hr : 0 < r) (hR : 0 < R) (he : F.EndHolomorphic r R) :
    CriticalAMO.Frame.HasVanishingSection (F.capped r R) ∨
      CriticalAMO.Frame.Framed (F.capped r R) :=
  (F.capped_smooth hh hm hr hR he).dichotomy

variable {v : ℂ → Vec}

theorem analytic_on_cap (hv : Regular (F.capped r R) v) (ha : inCap r R a) :
    AnalyticAt ℂ v a := by
  have h := hv a
  change AnalyticAt ℂ (fun w => F.cappedChart r R a w *ᵥ v w) a at h
  simpa [F.cap_eq ha] using h

theorem regular_atlas (hh : h ≠ 0) (hr : 0 < r) (hR : 0 < R)
    (he : F.EndHolomorphic r R) (hv : Regular (F.capped r R) v) :
    Regular (F.atlas (fun _ => 1) (by simp)) v := by
  intro a
  by_cases ha : a = 0
  · subst a
    rw [F.atlas_zero]
    simpa using F.analytic_on_cap hv (show inCap r R 0 from .inl (by simpa using hr.le))
  rw [F.atlas_ne _ ha]
  by_cases hc : inCap r R a
  · have hx := F.chart_analytic hh he ha (hc.eventually_collar hr hR).self_of_nhds
    exact analytic_mulVec hx (F.analytic_on_cap hv hc)
  · have h := hv a
    change AnalyticAt ℂ (fun w => F.cappedChart r R a w *ᵥ v w) a at h
    rwa [F.annulus_eq hc] at h

theorem capped_pullback (hh : h ≠ 0) (hm : Differentiable ℂ M)
    (hr : 0 < r) (hR : 0 < R) (he : F.EndHolomorphic r R)
    (hv : Regular (F.capped r R) v) (z : ℂ) : AnalyticAt ℂ (F.pullback v) z :=
  F.pullback_analytic _ hh hm (F.regular_atlas hh hr hR he hv) z

theorem pullback_ne (hv : ∀ w, v w ≠ 0) (z : ℂ) : F.pullback v z ≠ 0 := by
  intro h
  exact hv _ (mulVec_injective_of_det_ne_zero (show (F.E z).det ≠ 0 by
    rw [F.unimodular]; exact one_ne_zero) (h.trans (mulVec_zero _).symm))

theorem pullback_wedge (u v : ℂ → Vec) (z : ℂ) :
    CriticalAMO.Frame.wedge (F.pullback u z) (F.pullback v z) =
      CriticalAMO.Frame.wedge (u (project h z)) (v (project h z)) := by
  rw [pullback,pullback,CriticalAMO.Frame.wedge_change,F.unimodular,one_mul]

open CriticalAMO.Frame (wedge)
open CriticalAMO.Frame.Problem (EndValue)

/-- Both alternatives supply entire columns satisfying the input equation
on the logarithmic cover.  The original coordinates are retained for the
orders and normalizations at the two punctures. -/
theorem lifted_dichotomy (hh : h ≠ 0) (hm : Differentiable ℂ M)
    (hr : 0 < r) (hR : 0 < R) (he : F.EndHolomorphic r R) :
    let solution := fun v : ℂ → Vec => Regular (F.capped r R) v ∧
      (∀ z, AnalyticAt ℂ (F.pullback v) z) ∧
      ∀ z, F.pullback v (z+h) = M z *ᵥ F.pullback v z
    (∃ v : ℂ → Vec, ∃ n : ℕ, solution v ∧ (∀ w, v w ≠ 0) ∧ 1 ≤ n ∧
      OrderAtInfinity v n ∧ ∀ z, F.pullback v z ≠ 0) ∨
    (∃ u v : ℂ → Vec, solution u ∧ solution v ∧ EndValue u ![1,0] ∧
      EndValue v ![0,1] ∧ ∀ z, wedge (F.pullback u z) (F.pullback v z) = 1) := by
  intro solution
  have hsol (v : ℂ → Vec) (hv : Regular (F.capped r R) v) : solution v :=
    ⟨hv,F.capped_pullback hh hm hr hR he hv,F.pullback_shift hh v⟩
  rcases F.capped_dichotomy hh hm hr hR he with ⟨v,n,hv,hne,hn,ho⟩|⟨u,v,hu,hv,he₁,he₂,hw⟩
  · exact .inl ⟨v,n,hsol v hv,hne,hn,ho,F.pullback_ne hne⟩
  · exact .inr ⟨u,v,hsol u hu,hsol v hv,he₁,he₂,
      fun z => (F.pullback_wedge u v z).trans (hw _)⟩

end Frame

end CriticalAMO.SmoothCylinder
