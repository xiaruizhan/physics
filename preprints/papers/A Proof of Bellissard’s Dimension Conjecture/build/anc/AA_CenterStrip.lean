module

public import AA_CenterSlope
public import AA_CenterBound

/-! # Uniform Lipschitz bounds on lifted strips without horizontal cutoffs -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet
open Chambers Set
open Complex (I)
open scoped Real NNReal

variable {J : Set ℝ} {ε x k : ℝ}

namespace Angle

theorem phase_arg (x : ℝ) : phase (phase x).arg = phase x := by
  have hn : ‖phase x‖ = 1 := Circle.norm_coe _
  simpa [phase, Circle.coe_exp, hn] using Complex.norm_mul_exp_arg_mul_I (phase x)

theorem energy_congr {y : ℝ} (hxy : phase x = phase y) (k : ℝ) :
    energy x k = energy y k := by
  have hi := congrArg Complex.im hxy
  simp [phase, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hi
  rw [energy, energy, hi]

theorem center_congr {r y d : ℝ} (hxy : phase x = phase y) (hc : chart.Center r x k d) :
    chart.Center r y k d := by
  simpa only [Chart.Center, Chart.surface, Chart.velocity, chart, de, ds, hxy,
    energy_congr hxy k] using hc

theorem strip_bound (hJ : IsCompact J) (hn : 0 ∉ J) :
    ∃ L : ℝ≥0, chart.SlopeBound (univ ×ˢ J) L := by
  obtain ⟨L, hL⟩ := slope_bound ((isCompact_Icc (a := -π) (b := π)).prod hJ)
    (fun p hp h => hn (h ▸ hp.2))
  refine ⟨L, ?_⟩
  intro h x k d hx hd
  have hp : (phase x).arg ∈ Icc (-π) π :=
    ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  exact hL ⟨hp,hx.2⟩ (center_congr (phase_arg x).symm hd)

theorem strip_graph (hJ : IsCompact J) (hn : 0 ∉ J) :
    ∃ L : ℝ≥0, ∀ {a b r : ℝ} {q : ℕ} {g : ℝ → ℝ},
      0 < q → IsPrimitiveRoot (root r) q → uIoo a b ⊆ J →
      ContinuousOn g (uIcc a b) → DifferentiableOn ℝ g (uIoo a b) →
      (∀ y ∈ uIoo a b, center (root r) q (energy (g y) y) (phase (g y)) (I*y) = 0) →
      chart.TraceGraph L r g a b := by
  obtain ⟨L, hL⟩ := strip_bound hJ hn
  refine ⟨L, ?_⟩
  intro a b r q g hq hη hsub hc hd hz
  exact hL.traceGraph hq hη hc hd (fun y hy => ⟨mem_univ _, hsub hy⟩)
    (fun y hy => regular (fun h => hn (h ▸ hsub hy)) _) hz

end Angle

namespace Energy

def box : Set (ℝ × ℝ) := Icc (-8) 8 ×ˢ Icc (-(1/8)) (1/8)

theorem box_regular (hx : |x| ≤ 8) (hk : |k| ≤ 1/8) : r x k ^ 2 < 1 := by
  have h₁ : |x*k| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hx hk (abs_nonneg k) (by norm_num)).trans (by norm_num)
  have h₂ : |r x k| < 1 := by
    rw [r, abs_div, abs_neg, abs_of_pos (show 0 < 2 * (1+k^2) by positivity),
      div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg k]
  nlinarith [sq_abs (r x k), abs_nonneg (r x k)]

theorem box_bound (hε : ε^2 = 1) : ∃ L : ℝ≥0, (chart ε).SlopeBound box L :=
  slope_bound (isCompact_Icc.prod isCompact_Icc) hε
    (fun _ hp => box_regular (abs_le.mpr hp.1) (abs_le.mpr hp.2))

theorem strip_graph (hε : ε^2 = 1) :
    ∃ L : ℝ≥0, ∀ {a b u : ℝ} {q : ℕ} {g : ℝ → ℝ},
      0 < q → IsPrimitiveRoot (root u) q → (∀ y ∈ uIoo a b, |y| ≤ 1/8) →
      ContinuousOn g (uIcc a b) → DifferentiableOn ℝ g (uIoo a b) →
      (∀ y ∈ uIoo a b, (chart ε).surface (g y) y) →
      (∀ y ∈ uIoo a b, center (root u) q (g y) (phase ε (g y) y) (I*y) = 0) →
      (chart ε).TraceGraph L u g a b := by
  obtain ⟨L, hL⟩ := box_bound hε
  refine ⟨L, ?_⟩
  intro a b u q g hq hη hk hc hd hS hz
  have he (y : ℝ) (hy : y ∈ uIoo a b) : |g y| ≤ 8 := by
    have h := center_energy_lt_eight hq hη ((hk y hy).trans (by norm_num))
      (hS y hy).2 (hz y hy)
    simpa [chart] using h.le
  exact hL.traceGraph hq hη hc hd (fun y hy => ⟨abs_le.mp (he _ hy), abs_le.mp (hk y hy)⟩)
    (fun y hy => regular hε (box_regular (he y hy) (hk y hy))) hz

end Energy
end CriticalAMO.RotationJet
