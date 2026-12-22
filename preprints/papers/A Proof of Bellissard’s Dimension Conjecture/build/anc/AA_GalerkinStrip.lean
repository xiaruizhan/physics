module

public import AA_StripPrimitive
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Trial functions and energy estimates for simultaneous interpolation -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open HalfShift MeasureTheory Set
open scoped Real ComplexConjugate

abbrev Trial := ℂ → ℂ
abbrev Data := ℝ → ℂ
abbrev Operator := Trial →ₗ[ℂ] Data

variable {h c : ℝ} {u v : Trial} {g f : Data} {w : ℂ}

def space (h : ℝ) : Submodule ℂ Trial where
  carrier := {u | ∃ C, OnStrip u (-h) h C (3*π)}
  zero_mem' := ⟨0,by positivity,fun _ _ => differentiableAt_const _,fun _ _ => by simp⟩
  add_mem' := by
    rintro u v ⟨B,hu⟩ ⟨C,hv⟩
    refine ⟨B+C,hu.rate,fun z hz => (hu.holo z hz).add (hv.holo z hz),?_⟩
    intro z hz
    rw [Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hu.bound _ hz) (hv.bound _ hz))
  smul_mem' := by
    rintro a u ⟨C,hu⟩
    refine ⟨‖a‖*C,hu.rate,fun z hz => (hu.holo z hz).const_mul a,?_⟩
    intro z hz
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.bound _ hz) (norm_nonneg _)

def line : Trial →ₗ[ℂ] Data where
  toFun u := fun x => u x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def test (f g : Data) := ∫ x, conj (f x) * g x

def mass (g : Data) := ∫ x, ‖g x‖^2

def cost (h : ℝ) (u : Trial) := energy u (h/2) (2*π)

theorem line_lp (hh : 0 < h) (hu : u ∈ space h) : MemLp (line u) 2 := by
  obtain ⟨C,hu⟩ := hu
  have hc : Continuous (line u) := by
    change Continuous (fun x : ℝ => u x)
    simpa only [pt_zero] using hu.line_continuous (y := 0)
      (Icc_subset_uIcc ⟨by linarith,hh.le⟩)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
    (hu.integrable_mass hh.le)

theorem line_le (hh : 0 < h) (hu : u ∈ space h) :
    4 * mass (line u) ≤ cost h u := by
  obtain ⟨C,hu⟩ := hu
  exact hu.four_mass_le (by rw [abs_of_pos (by positivity : 0 < h/2)]; linarith)
    (by positivity) (by linarith [Real.pi_pos])

theorem eval_le (hh : 0 < h) (hu : u ∈ space h) (hw : |w.im| ≤ h/4) :
    h * ‖u w‖^2 ≤ 4 * cost h u := by
  obtain ⟨C,hu⟩ := hu
  rw [mul_comm]
  exact (le_div_iff₀ hh).mp (hu.r6 hh hw _)

theorem test_integrable (hf : MemLp f 2) (hg : MemLp g 2) :
    Integrable (fun x => conj (f x) * g x) := hf.star.integrable_mul hg

theorem mass_integrable (hf : MemLp f 2) : Integrable (fun x => ‖f x‖^2) :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

theorem test_bound (hf : MemLp f 2) (hg : MemLp g 2) {r : ℝ} (hr : 0 ≤ r) :
    2 * r * (test f g).re ≤ r^2 * mass f + mass g := by
  have hi := test_integrable hf hg
  have hre : (∫ x, (conj (f x) * g x).re) = (test f g).re := integral_re hi
  rw [← hre, mass,mass, ← integral_const_mul,
    ← integral_const_mul, ← integral_add ((mass_integrable hf).const_mul _) (mass_integrable hg)]
  apply integral_mono (hi.re.const_mul _) (((mass_integrable hf).const_mul _).add
    (mass_integrable hg))
  intro x
  have hle := mul_le_mul_of_nonneg_left (Complex.re_le_norm (conj (f x) * g x))
    (by positivity : 0 ≤ 2*r)
  rw [norm_mul,Complex.norm_conj] at hle
  simp only [Pi.add_apply]
  apply hle.trans
  nlinarith [sq_nonneg (r * ‖f x‖ - ‖g x‖)]

structure Coercive (h c : ℝ) (L : Operator) : Prop where
  step : 0 < h
  margin : 0 < c
  lp : ∀ u ∈ space h, MemLp (L u) 2
  lower : ∀ u ∈ space h, c * cost h u ≤ (test (line u) (L u)).re

variable {L : Operator}

theorem Coercive.estimate (a : Coercive h c L)
    (hu : u ∈ space h) (hg : MemLp g 2) (he : test (line u) (L u) = test (line u) g)
    (hw : |w.im| ≤ h/4) :
    h * (c * ‖u w‖)^2 ≤ mass g := by
  have b := a.lower _ hu
  rw [he] at b
  have hc := a.margin
  have he₁ := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*(4*c))
  have he₂ := mul_le_mul_of_nonneg_left (line_le a.step hu) (by positivity : 0 ≤ 4*c^2)
  have he₃ := mul_le_mul_of_nonneg_left (eval_le a.step hu hw) (sq_nonneg c)
  linarith only [he₁,he₂,he₃,test_bound (line_lp a.step hu) hg (by positivity : 0 ≤ 4*c)]

theorem Coercive.zero (a : Coercive h c L)
    (hu : u ∈ space h) (he : test (line u) (L u) = 0)
    (hw : |w.im| ≤ h/4) : u w = 0 := by
  have hm := a.lower _ hu
  rw [he,Complex.zero_re] at hm
  have hc : cost h u ≤ 0 := nonpos_of_mul_nonpos_right hm a.margin
  have hz := (eval_le a.step hu hw).trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hc)
  by_contra hn
  exact (mul_pos a.step (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge hz

theorem Coercive.line_zero (a : Coercive h c L)
    (hu : u ∈ space h) (he : test (line u) (L u) = 0) : line u = 0 := by
  funext x
  exact a.zero hu he (w := (x:ℂ)) (by simp; linarith [a.step])

end CriticalAMO.Galerkin
