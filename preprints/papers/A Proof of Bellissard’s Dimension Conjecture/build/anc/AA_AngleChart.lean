module

public import AA_EnergyChart
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Angle charts away from the Harper slice -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet.Angle
open Complex (I)
open Tangent (horizontal vertical paramJet)
open Filter
open scoped Topology

def phase (x : ℝ) := (Circle.exp x : ℂ)
def energy (x k : ℝ) := -(2*(1+k^2)*Real.sin x)/k

def ds (x d : ℝ) := (d:ℂ) * I * phase x

def implicitE (e s t v : ℂ) : ℂ :=
  -((e*t + 2*s*(1-t^2))*v + (e*s + 2*t*(1-s^2))*I) / (s*t)

def de (x k d : ℝ) := implicitE (energy x k) (phase x) (I*k) (ds x d)

def chart : Chart where
  energy := energy
  phase := fun x _ => phase x
  de := de
  ds := fun x _ d => ds x d

variable {x k d : ℝ}

theorem phase_ne (x : ℝ) : phase x ≠ 0 := Circle.coe_ne_zero _

theorem surface (hk : k ≠ 0) (x : ℝ) : chart.surface x k := by
  have h : phase x = (Real.cos x:ℂ) + (Real.sin x:ℂ) * I := by
    rw [phase, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hs := (Energy.unit_pair (Real.cos_sq_add_sin_sq x)).2
  rw [← h] at hs
  refine ⟨Circle.norm_coe _, ?_⟩
  change (energy x k:ℂ) * phase x * (I*k) + (1-(I*k)^2)*(phase x^2-1) = 0
  rw [hs, mul_pow, Complex.I_sq]
  unfold energy
  push_cast
  field_simp
  ring

theorem phase_deriv {f : ℝ → ℝ} (hf : HasDerivAt f d k) :
    HasDerivAt (fun y => phase (f y)) (ds (f k) d) k := by
  simpa [phase, ds, Circle.coe_exp, mul_comm] using! (hf.ofReal_comp.mul_const I).cexp

theorem implicit_deriv {e s t : ℝ → ℂ} {u v : ℂ}
    (he : HasDerivAt e u k) (hs : HasDerivAt s v k) (ht : HasDerivAt t I k)
    (hn : s k * t k ≠ 0)
    (hz : ∀ᶠ y in 𝓝 k, e y*s y*t y+(1-t y^2)*(s y^2-1) = 0) :
    u = implicitE (e k) (s k) (t k) v := by
  have h := ((he.mul hs).mul ht).add
    (((ht.pow 2).const_sub 1).mul ((hs.pow 2).sub_const 1))
  have heq := h.unique ((hasDerivAt_const k (0:ℂ)).congr_of_eventuallyEq hz)
  unfold implicitE
  rw [eq_div_iff hn]
  simp only [Pi.mul_apply, Pi.pow_apply] at heq
  linear_combination heq

theorem regular (hk : k ≠ 0) (x : ℝ) : chart.Regular x k := by
  refine ⟨surface hk x, ?_⟩
  intro f d hx hf
  subst x
  have hs := phase_deriv hf
  refine ⟨?_, hs⟩
  have ht : HasDerivAt (fun y : ℝ => I*y) I k := by
    simpa using (hasDerivAt_id' k).ofReal_comp.const_mul I
  have he : DifferentiableAt ℝ (fun y => energy (f y) y) k := by
    unfold energy
    have hdf := hf.differentiableAt
    fun_prop (disch := assumption)
  have hder := he.hasDerivAt.ofReal_comp
  have hen := implicit_deriv hder hs ht (mul_ne_zero (phase_ne _) (by simp [hk]))
    (by filter_upwards [eventually_ne_nhds hk] with y hy; exact (surface hy (f y)).2)
  rw [hen] at hder
  exact hder

theorem velocity_eq (hk : k ≠ 0) (x d : ℝ) :
    chart.velocity x k d =
      (d:ℂ) • horizontal (energy x k) (phase x) (I*k) +
        vertical (energy x k) (phase x) (I*k) := by
  have ht : I*(k:ℂ) ≠ 0 := by simp [hk]
  simp [Chart.velocity, chart, ds, de, horizontal, vertical, ht, paramJet, implicitE]
  repeat' first | constructor | ring

theorem cp : Continuous phase :=
  continuous_subtypeVal.comp Circle.exp.continuous

theorem ce (hk : k ≠ 0) (x : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => energy p.1 p.2) (x,k) := by
  unfold energy
  exact ContinuousAt.div (by fun_prop) continuous_snd.continuousAt hk

theorem ct_ds : Continuous (fun p : ℝ × ℝ × ℝ => ds p.1 p.2.2) := by
  have h := cp
  unfold ds
  fun_prop

theorem ct_de (hk : k ≠ 0) (x d : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => de p.1 p.2.1 p.2.2) (x,k,d) := by
  have hs : ContinuousAt (fun p : ℝ × ℝ × ℝ => phase p.1) (x,k,d) :=
    (cp.comp continuous_fst).continuousAt
  have he : ContinuousAt (fun p : ℝ × ℝ × ℝ => energy p.1 p.2.1) (x,k,d) :=
    by
      unfold energy
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hk
  have hd := ct_ds.continuousAt (x := (x,k,d))
  have ht : ContinuousAt (fun p : ℝ × ℝ × ℝ => I*p.2.1) (x,k,d) := by fun_prop
  unfold de implicitE
  apply ContinuousAt.div
  · fun_prop
  · exact hs.mul ht
  · exact mul_ne_zero (phase_ne _) (by simp [hk])

set_option maxHeartbeats 550000 in
theorem velocity_cont (hk : k ≠ 0) (x d : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => chart.velocity p.1 p.2.1 p.2.2) (x,k,d) := by
  let F := fun p : ℝ × ℝ × ℝ =>
    (phase p.1, I*p.2.1, de p.1 p.2.1 p.2.2, ds p.1 p.2.2)
  have ht : Continuous (fun p : ℝ × ℝ × ℝ => I*p.2.1) := by fun_prop
  have hs : Continuous (fun p : ℝ × ℝ × ℝ => phase p.1) := cp.comp continuous_fst
  have hf : ContinuousAt F (x,k,d) := hs.continuousAt.prodMk
    (ht.continuousAt.prodMk ((ct_de hk x d).prodMk ct_ds.continuousAt))
  have hv := Energy.ct_jet.continuousAt.comp hf
  simpa only [Function.comp_def, F, Chart.velocity, chart] using hv

theorem adapted (hk : k ≠ 0) (x : ℝ) : chart.Adapted x k where
  onSurface := surface hk x
  ce := ce hk x
  cs := (cp.comp continuous_fst).continuousAt
  cv := velocity_cont hk x
  velocity_eq := velocity_eq hk x

end CriticalAMO.RotationJet.Angle
