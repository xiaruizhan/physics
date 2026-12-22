module

public import AA_GermUniform

/-! # Independence of the choice of the normalized end -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Matrix Filter Set LaurentEnd Cohomology GaussianEnd Monodromy.ChartChoice
open Tangent (Mat)
open Monodromy (Construction)
open scoped Topology Matrix.Norms.Elementwise

variable {h : ℝ} {A B : ℂ → Mat} {e s t : ℂ}

theorem normalized_unique (hd : Gauss.SmallDivisor h)
    (a : IsNormalized e s t (rotation h) A) (b : IsNormalized e s t (rotation h) B) :
    A =ᶠ[𝓝 0] B := by
  have ha : AnalyticAt ℂ A 0 :=
    AnalyticAt.pi (f := fun i z => A z i) fun i =>
      AnalyticAt.pi (f := fun j z => A z i j) (a.analytic i)
  have hb : AnalyticAt ℂ B 0 :=
    AnalyticAt.pi (f := fun i z => B z i) fun i =>
      AnalyticAt.pi (f := fun j z => B z i j) (b.analytic i)
  have hn := a.det.self_of_nhds.trans_ne (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨R,_,_,he⟩ := relative_germ (M := transfer e s t) hd ha hb hn
    (b.det.self_of_nhds.trans_ne (neg_ne_zero.mpr one_ne_zero))
    (by simpa only [GermLaw,twist,Monodromy.OrdinaryRigidity.twist_diag] using a.equation)
    (by simpa only [GermLaw,twist,Monodromy.OrdinaryRigidity.twist_diag] using b.equation)
  have h₀ := he.self_of_nhds
  rw [b.center,← a.center] at h₀
  have hr := congrArg (fun X => (A 0)⁻¹ * X) h₀
  simp only [← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),one_mul] at hr
  filter_upwards [he] with z hz
  rw [hz,← hr,mul_one]

theorem normalized_above (hd : Gauss.SmallDivisor h)
    (a : IsNormalized e s t (rotation h) A) (b : IsNormalized e s t (rotation h) B) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ z.im → upper A h z = upper B h z := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (phase_tendsto.eventually
    ((normalized_unique hd a b).filter_mono nhdsWithin_le_nhds)))
  exact ⟨R,fun z hz => by rw [upper,upper,hR _ hz z rfl]⟩

end CriticalAMO.EndParam
