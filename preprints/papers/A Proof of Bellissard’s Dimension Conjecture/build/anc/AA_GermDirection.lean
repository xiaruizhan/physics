module

public import AA_GermFamily
public import AA_LaurentEnd
import Mathlib.Tactic.LinearCombination

/-! # Uniform analytic directions for the actual rank-one Laurent end -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Filter Set LaurentEnd Cohomology
open Tangent (Mat c0 p0 q0)
open scoped Topology
attribute [local fun_prop] analyticAt_fst analyticAt_snd

abbrev Data := ℂ × ℂ × ℂ
abbrev pointD (p : Data × ℂ) := D₀ p.1.1 p.1.2.1 p.1.2.2 p.2
def adj (p : (Data × ℂ) × ℂ) := adjAction p.1.1.1 p.1.1.2.1 p.1.1.2.2 (p.1.2,p.2)
def fwd (η : ℂ) (p : (Data × ℂ) × ℂ) :=
  forwardAction p.1.1.1 p.1.1.2.1 p.1.1.2.2 η (p.1.2,p.2)

theorem entries (x : Data × ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun p => pointD p i j) x := by
  fin_cases i <;> fin_cases j <;> simp [pointD,D₀,c0,p0,q0] <;> fun_prop

theorem analytic_adj (x : Data) : AnalyticAt ℂ adj ((x,0),x.2.2) := by
  have hn (i j) : AnalyticAt ℂ (fun p : (Data × ℂ) × ℂ => pointD p.1 i j) ((x,0),x.2.2) :=
    (entries _ i j).comp analyticAt_fst
  exact (((hn 1 1).mul analyticAt_snd).sub (hn 0 1)).div
    ((hn 0 0).sub ((hn 1 0).mul analyticAt_snd)) (by simp [q0])

theorem analytic_fwd (x : Data) (η : ℂ) : AnalyticAt ℂ (fwd η) ((x,0),0) := by
  have hp : AnalyticAt ℂ (fun p : (Data × ℂ) × ℂ => (p.1.1,η⁻¹*p.1.2)) ((x,0),0) := by
    fun_prop
  have hn (i j) : AnalyticAt ℂ
      (fun p : (Data × ℂ) × ℂ => pointD (p.1.1,η⁻¹*p.1.2) i j) ((x,0),0) :=
    (entries _ i j).comp hp
  exact ((hn 1 0).add ((hn 1 1).mul analyticAt_snd)).div
    ((hn 0 0).add ((hn 0 1).mul analyticAt_snd)) (by simp [q0])

theorem rotate (x : Data) (η : ℂ) :
    Tendsto (fun p : Data × ℂ => (p.1,η*p.2)) (𝓝 (x,0)) (𝓝 (x,0)) := by
  have hc : Continuous (fun p : Data × ℂ => (p.1,η*p.2)) := by fun_prop
  simpa using hc.tendsto (x,0)

theorem directions (x : Data) {η : ℂ} (hη : ‖η‖ = 1) :
    ∃ u v : Data → ℂ → ℂ, Control x u ∧ Control x v ∧
      (∀ᶠ p in 𝓝 x, u p 0 = p.2.2 ∧ v p 0 = 0) ∧
      ∀ᶠ p : Data × ℂ in 𝓝 (x,0),
        pointD p 0 0 * u p.1 p.2 + pointD p 0 1 =
          (pointD p 1 0 * u p.1 p.2 + pointD p 1 1) * u p.1 (η*p.2) ∧
        pointD p 1 0 + pointD p 1 1 * v p.1 p.2 =
          (pointD p 0 0 + pointD p 0 1 * v p.1 p.2) * v p.1 (η*p.2) := by
  obtain ⟨u,hu,-,hE⟩ := family (analytic_adj x)
    (Eventually.of_forall fun v => by simp [adj,adjAction,q0]) hη
  obtain ⟨v,hv,hv₀,hG⟩ := family (η := η⁻¹) (analytic_fwd x η)
    (Eventually.of_forall fun v => by simp [fwd,forwardAction,q0]) (by simp [hη])
  refine ⟨u,v,hu,hv,?_,?_⟩
  · have hc : ContinuousAt (fun p : Data => (p,(0:ℂ))) x := by fun_prop
    filter_upwards [hc.eventually hE,hc.eventually hG] with p h₁ h₂
    simpa [adj,adjAction,fwd,forwardAction,q0] using And.intro h₁ h₂
  have hη₀ := norm_ne_zero_iff.mp (hη.trans_ne one_ne_zero)
  have hu' : ContinuousAt (fun p : Data × ℂ => u p.1 (η*p.2)) (x,0) :=
    hu.cont.comp_of_eq (f := fun p : Data × ℂ => (p.1,η*p.2)) (by fun_prop) (by simp)
  have hc (i j) := (entries (x,0) i j).continuousAt
  have hn := ((hc 0 0).sub ((hc 1 0).mul hu')).eventually_ne (y := 0) (by simp [pointD,q0])
  have hm := ((hc 0 0).add ((hc 0 1).mul hv.cont)).eventually_ne
    (y := 0) (by simp [pointD,q0,hv₀])
  filter_upwards [hE,(rotate x η).eventually hG,hn,hm] with p h₁ h₂ hn hm
  dsimp only [adj,adjAction] at h₁
  simp only [fwd,forwardAction,inv_mul_cancel_left₀ hη₀] at h₂
  simp only [Pi.sub_apply,Pi.mul_apply] at hn
  constructor
  · unfold pointD
    linear_combination (eq_div_iff hn).mp h₁
  · exact ((eq_div_iff hm).mp h₂).symm.trans (mul_comm _ _)

end CriticalAMO.EndParam
