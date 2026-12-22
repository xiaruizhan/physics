module

public import AA_TraceGraph
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # The two energy charts through k=0, with no division by k -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet
open Complex (I)
open Tangent (horizontal vertical paramJet)
open scoped Topology

namespace Energy

def r (x k : ℝ) := -(x*k) / (2*(1+k^2))

def dr (x k d : ℝ) :=
  ((-(d*k+x)) * (2*(1+k^2)) - (-(x*k)) * (2*(2*k))) / (2*(1+k^2))^2

def phase (ε x k : ℝ) : ℂ :=
  ↑(ε * Real.sqrt (1-r x k ^ 2)) + ↑(r x k) * I

def ds (ε x k d : ℝ) : ℂ :=
  ↑(ε * (-(2 * r x k * dr x k d) / (2 * Real.sqrt (1-r x k ^ 2)))) + ↑(dr x k d) * I

def chart (ε : ℝ) : Chart where
  energy := fun x _ => x
  phase := phase ε
  de := fun _ _ d => d
  ds := ds ε

variable {ε x k d : ℝ}

theorem unit_pair {a b : ℝ} (h : a^2 + b^2 = 1) :
    ‖(a:ℂ)+b*I‖ = 1 ∧ ((a:ℂ)+b*I)^2-1 = 2*(b:ℂ)*I*(a+b*I) := by
  constructor
  · rw [Complex.norm_def]
    simp [Complex.normSq_apply, ← pow_two, h]
  · have he : (a:ℂ)^2 + (b:ℂ)^2 = 1 := by exact_mod_cast h
    linear_combination he - (b:ℂ)^2 * Complex.I_sq

theorem surface (hε : ε^2 = 1) (hr : r x k ^ 2 ≤ 1) :
    (chart ε).surface x k := by
  have hn : (ε * Real.sqrt (1-r x k ^ 2))^2 + r x k ^ 2 = 1 := by
    rw [mul_pow, hε, one_mul, Real.sq_sqrt (sub_nonneg.mpr hr), sub_add_cancel]
  obtain ⟨h₁,h₂⟩ := unit_pair hn
  refine ⟨h₁, ?_⟩
  have he : (x:ℂ)*k + 2*(1+(k:ℂ)^2)*r x k = 0 := by
    norm_cast
    unfold r
    rw [mul_div_cancel₀ _ (by positivity)]
    ring
  change (x:ℂ) * phase ε x k * (I*k) + (1-(I*k)^2)*(phase ε x k^2-1) = 0
  change phase ε x k ^ 2 - 1 = _ * phase ε x k at h₂
  rw [h₂, mul_pow, Complex.I_sq]
  linear_combination phase ε x k * I * he

theorem r_deriv {f : ℝ → ℝ} (hf : HasDerivAt f d k) :
    HasDerivAt (fun y => r (f y) y) (dr (f k) k d) k := by
  have h := ((hf.mul (hasDerivAt_id' k)).neg).div
    ((((hasDerivAt_id' k).pow 2).const_add 1).const_mul 2) (by dsimp; positivity)
  simpa [r, dr] using! h

theorem regular (hε : ε^2 = 1) (hr : r x k ^ 2 < 1) :
    (chart ε).Regular x k := by
  refine ⟨surface hε hr.le, ?_⟩
  intro f d hx hf
  subst x
  refine ⟨hf.ofReal_comp, ?_⟩
  have hd := r_deriv hf
  have hs := (((hd.pow 2).const_sub 1).sqrt (sub_pos.mpr hr).ne').const_mul ε
  simpa [chart, ds, phase] using! hs.ofReal_comp.add (hd.ofReal_comp.mul_const I)

theorem ct_r : Continuous (fun p : ℝ × ℝ => r p.1 p.2) := by
  unfold r
  exact (continuous_fst.mul continuous_snd).neg.div (by fun_prop) (fun p => by positivity)

theorem ct_s (ε : ℝ) : Continuous (fun p : ℝ × ℝ => phase ε p.1 p.2) := by
  have h := ct_r
  unfold phase
  fun_prop

theorem velocity_zero (ε x d : ℝ) :
    (chart ε).velocity x 0 d =
      (d:ℂ) • horizontal x (phase ε x 0) (I*↑(0:ℝ)) + vertical x (phase ε x 0) (I*↑(0:ℝ)) := by
  simp [Chart.velocity, chart, horizontal, vertical, paramJet, ds, r, dr]
  constructor <;> ring

theorem ct_dr : Continuous (fun p : ℝ × ℝ × ℝ => dr p.1 p.2.1 p.2.2) := by
  unfold dr
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p; positivity

theorem ct_ds (ε x d : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => ds ε p.1 p.2.1 p.2.2) (x,0,d) := by
  have hr : Continuous (fun p : ℝ × ℝ × ℝ => r p.1 p.2.1) :=
    ct_r.comp (continuous_fst.prodMk continuous_snd.fst)
  have hd := ct_dr
  have hdiv : ContinuousAt (fun p : ℝ × ℝ × ℝ =>
      -(2 * r p.1 p.2.1 * dr p.1 p.2.1 p.2.2) /
        (2 * Real.sqrt (1-r p.1 p.2.1 ^ 2))) (x,0,d) := by
    apply ContinuousAt.div
    · fun_prop
    · apply Continuous.continuousAt
      fun_prop
    · simp [r]
  unfold ds
  fun_prop

theorem ct_jet : Continuous (fun p : ℂ × ℂ × ℂ × ℂ =>
    paramJet p.1 p.2.1 p.2.2.1 p.2.2.2 I) := by
  unfold paramJet
  apply Continuous.prodMk
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · exact continuous_const

set_option maxHeartbeats 550000 in
theorem velocity_cont (ε x d : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => (chart ε).velocity p.1 p.2.1 p.2.2) (x,0,d) := by
  have hd := ct_ds ε x d
  have hs : Continuous (fun p : ℝ × ℝ × ℝ => phase ε p.1 p.2.1) :=
    (ct_s ε).comp (continuous_fst.prodMk continuous_snd.fst)
  let F := fun p : ℝ × ℝ × ℝ =>
    (phase ε p.1 p.2.1, I*p.2.1, (p.2.2:ℂ), ds ε p.1 p.2.1 p.2.2)
  have ht : Continuous (fun p : ℝ × ℝ × ℝ => I*p.2.1) := by fun_prop
  have he : Continuous (fun p : ℝ × ℝ × ℝ => (p.2.2 : ℂ)) := by fun_prop
  have hf : ContinuousAt F (x,0,d) :=
    hs.continuousAt.prodMk (ht.continuousAt.prodMk (he.continuousAt.prodMk hd))
  have hv := ct_jet.continuousAt.comp hf
  simpa only [Function.comp_def, F, Chart.velocity, chart] using hv

theorem adapted (hε : ε^2 = 1) (x : ℝ) : (chart ε).Adapted x 0 where
  onSurface := surface (x := x) (k := 0) hε (by simp [r])
  ce := continuous_fst.continuousAt
  cs := (ct_s ε).continuousAt
  cv := velocity_cont ε x
  velocity_eq := velocity_zero ε x

end Energy
end CriticalAMO.RotationJet
