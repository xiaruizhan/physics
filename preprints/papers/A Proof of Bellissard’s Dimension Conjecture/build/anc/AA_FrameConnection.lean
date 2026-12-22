module

public import AA_FrameDichotomy

/-! # Derive the Cauchy coefficient from a smooth frame and holomorphic transitions -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open Tangent Matrix FrameSection MoreraLimit Filter Topology Set
open scoped Matrix.Norms.Elementwise

variable {z : ℂ} {B G H : ℂ → Mat} {a : Atlas}

/-- Only C¹ regularity is needed. The transition equation is imposed on
germs, not on a preassigned cover of the sphere. -/
structure SmoothAtlas (a : Atlas) : Prop where
  vol : VolumeFrame a
  smooth : ∀ z, ContDiffAt ℝ 1 (a.B z) z
  change : ∀ z, ∀ᶠ y in 𝓝 z, ∃ H : ℂ → Mat, AnalyticAt ℂ H y ∧
    ∀ᶠ w in 𝓝 y, a.B z w = H w * a.B y w
  far : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R < ‖z‖ → ∀ᶠ w in 𝓝 z, a.B z w = 1

theorem holomorphic_left (hH : DifferentiableAt ℂ H z)
    (hB : DifferentiableAt ℝ B z) (hG : DifferentiableAt ℝ G z)
    (he : ∀ᶠ w in 𝓝 z, B w = H w * G w) :
    dbar B z = H z * dbar G z := by
  apply Matrix.ext_of_mulVec_single
  intro i
  let v : Col := Pi.single i 1
  have h₀ := dbar_of_holomorphic (z := z) (f := fun _ => v) (differentiableAt_const _)
  have h₁ := dbar_mulVec hB (differentiableAt_const v)
  have h₂ := dbar_mulVec hG (differentiableAt_const v)
  have hd : DifferentiableAt ℝ (fun x => G x *ᵥ v) z := by
    apply differentiableAt_pi.mpr
    intro j
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    fun_prop
  have h₃ := dbar_mulVec (hH.restrictScalars ℝ) hd
  have hh : (fun x => B x *ᵥ v) =ᶠ[𝓝 z] (fun x => H x *ᵥ (G x *ᵥ v)) := by
    filter_upwards [he] with w hw
    rw [hw,mulVec_mulVec]
  have hd' : dbar (fun x => B x *ᵥ v) z = dbar (fun x => H x *ᵥ (G x *ᵥ v)) z := by
    unfold dbar
    rw [hh.fderiv_eq]
  rw [h₁,h₃,h₂,h₀,dbar_of_holomorphic hH] at hd'
  simpa only [mulVec_zero,add_zero,zero_mulVec,zero_add,mulVec_mulVec,zero_mul] using hd'

def coeff (a : Atlas) (z : ℂ) : Mat :=
  (a.B z z).adjugate * dbar (a.B z) z

theorem SmoothAtlas.self (h : SmoothAtlas a) (z : ℂ) :
    dbar (a.B z) z = a.B z z * coeff a z := by
  rw [coeff,← mul_assoc,mul_adjugate,(h.vol z).self_of_nhds,one_smul,one_mul]

theorem SmoothAtlas.change_coeff (h : SmoothAtlas a) (z : ℂ) :
    ∀ᶠ y in 𝓝 z, dbar (a.B z) y = a.B z y * coeff a y := by
  filter_upwards [h.change z, (h.smooth z).eventually (by simp)] with y hy hs
  obtain ⟨H,hH,he⟩ := hy
  rw [holomorphic_left hH.differentiableAt (hs.differentiableAt one_ne_zero)
    ((h.smooth y).differentiableAt one_ne_zero) he,
    h.self y, he.self_of_nhds, mul_assoc]

theorem deriv_cont (h : ContDiffAt ℝ 1 B z) : ContinuousAt (dbar B) z := by
  have hc := h.continuousAt_fderiv one_ne_zero
  unfold dbar
  fun_prop

theorem adj_cont : Continuous (Matrix.adjugate : Mat → Mat) := by
  simp_rw [funext (fun M : Mat => adjugate_fin_two M)]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

theorem SmoothAtlas.continuous (h : SmoothAtlas a) : Continuous (coeff a) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hc : ContinuousAt (fun w => (a.B z w).adjugate * dbar (a.B z) w) z :=
    (adj_cont.continuousAt.comp (h.smooth z).continuousAt).mul (deriv_cont (h.smooth z))
  apply hc.congr
  filter_upwards [h.change_coeff z,h.vol z] with y hy hv
  simp only [hy,← mul_assoc, adjugate_mul,hv,one_smul,one_mul]

theorem SmoothAtlas.exists_adapted (h : SmoothAtlas a) : ∃ p : Problem, p.Adapts a := by
  obtain ⟨R,hR,hf⟩ := h.far
  have hb (z : ℂ) (hz : R < ‖z‖) : coeff a z = 0 := by
    have he : a.B z =ᶠ[𝓝 z] fun _ => (1 : Mat) := hf z hz
    have hd := (differentiableAt_const (𝕜 := ℂ) (x := z) (1 : Mat)).congr_of_eventuallyEq he
    rw [coeff,dbar_of_holomorphic hd,mul_zero]
  refine ⟨⟨R,hR,coeff a,h.continuous,hb⟩,?_⟩
  intro z
  let S := {y | dbar (a.B z) y = a.B z y * coeff a y ∧ ContDiffAt ℝ 1 (a.B z) y}
  have hn : S ∈ 𝓝 z := (h.change_coeff z).and ((h.smooth z).eventually (by simp))
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp hn
  refine ⟨U,hz,ho,?_,?_,?_⟩
  · exact fun y hy => ((hU hy).2.differentiableAt one_ne_zero).differentiableWithinAt
  · exact fun y hy => (deriv_cont (hU hy).2).continuousWithinAt
  · exact fun y hy => (hU hy).1

theorem SmoothAtlas.dichotomy (h : SmoothAtlas a) : HasVanishingSection a ∨ Framed a := by
  obtain ⟨p,hp⟩ := h.exists_adapted
  exact Frame.dichotomy h.vol hp

end CriticalAMO.Frame
