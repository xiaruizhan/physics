module

public import AA_JointKernel
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.LinearCombination

/-! # Laurent responses for actual circle rotations, including the Harper slice -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet
open ConePairing ConeBridge Joint
open Tangent (c0 p0 q0 horizontal vertical Jet)
open Complex (I)
open scoped Real Topology

def rot (h : ℝ) (x : Circle) := Circle.exp (2 * π * h) * x

abbrev z (x : Circle) : ℂ := x

theorem cRot : Continuous (fun p : ℝ × Circle => rot p.1 p.2) :=
  (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).mul continuous_snd

theorem rot_infinite {h : ℝ} (hh : Irrational h) :
    Function.Injective (fun n : ℕ => (Circle.exp (2 * π * h) : ℂ)^n) := by
  intro m n hmn
  have h₁ : Circle.exp (m * (2 * π * h)) = Circle.exp (n * (2 * π * h)) := by
    rw [Circle.exp_natCast_mul, Circle.exp_natCast_mul]
    exact Circle.ext hmn
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.mp h₁
  by_contra hne
  apply (hh.intCast_mul (m := (m:ℤ)-n) (sub_ne_zero.mpr (by exact_mod_cast hne))).ne_int l
  push_cast
  apply mul_left_cancel₀ (show 2 * π ≠ 0 by positivity)
  linear_combination hl

def F (e : ℝ) (s : ℂ) (k : ℝ) :=
  laurent z (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k))

def N (e : ℝ) (s : ℂ) (k : ℝ) :=
  inverse z (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k))

def accepts (h e : ℝ) (s : ℂ) (k : ℝ) (δ : Jet) :=
  Attained k ConeLift.u ConeLift.v (rot h) (F e s k) (N e s k) (eval z δ)

theorem unique {h e k : ℝ} {s : ℂ} (hh : Irrational h) (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) {r d : ℝ}
    (hr : accepts h e s k ((r : ℂ) • horizontal e s (I*k) + vertical e s (I*k)))
    (hd : accepts h e s k ((d : ℂ) • horizontal e s (I*k) + vertical e s (I*k))) :
    r = d := by
  have hT : Continuous (rot h) := continuous_const.mul continuous_id
  have b := Base.ofSurface Circle.measurable_coe Circle.coe_injective Circle.norm_coe
    (Circle.coe_ne_zero _) (rot_infinite hh) hT.measurable (fun _ => rfl) hS
  exact Complex.ofReal_injective (unique_slope (r₁ := (r:ℂ)) (r₂ := (d:ℂ)) b hT hs rfl hS hr hd)

variable {P : Type*} [TopologicalSpace P]

private theorem cLaurent {C A B : P → Mat} {x : P → Circle}
    (hc : Continuous C) (ha : Continuous A) (hb : Continuous B) (hx : Continuous x) :
    Continuous (fun p => laurent z (C p) (A p) (B p) (x p)) := by
  have hz : Continuous (fun p => z (x p)) := continuous_subtypeVal.comp hx
  exact (hc.sub (hz.smul ha)).sub ((hz.inv₀ (fun p => Circle.coe_ne_zero _)).smul hb)

/-- The parameters need not stay on the surface to prove closedness. In
particular no nonsingularity or continuity of a choice of law is needed. -/
theorem closed {h e k : P → ℝ} {s : P → ℂ} {δ : P → Jet}
    (hh : Continuous h) (he : Continuous e) (hs : Continuous s)
    (hk : Continuous k) (hd : Continuous δ) :
    IsClosed {p | accepts (h p) (e p) (s p) (k p) (δ p)} := by
  have hc : Continuous (fun p : P × Circle => c0 (e p.1) (s p.1) (I * k p.1)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [c0] <;> fun_prop
  have hp : Continuous (fun p : P × Circle => p0 (I * k p.1)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [p0] <;> fun_prop
  have hq : Continuous (fun p : P × Circle => q0 (I * k p.1)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [q0] <;> fun_prop
  apply closed_attained hk ConeLift.cu ConeLift.cv
  · exact cRot.comp ((hh.comp continuous_fst).prodMk continuous_snd)
  · exact cLaurent hc hp hq continuous_snd
  · exact cLaurent ((hc.matrix_trace.smul (continuous_const (y := (1:Mat)))).sub hc)
      (continuous_const.sub hp) (continuous_const.sub hq) continuous_snd
  · have hδ : Continuous (fun p : P × Circle => δ p.1) := hd.comp continuous_fst
    exact cLaurent hδ.fst hδ.snd.fst hδ.snd.snd continuous_snd

open Filter

theorem accepts.limit {ι : Type*} {l : Filter ι} [l.NeBot] {a b r : ι → ℝ} {u : ι → ℂ}
    {D : ι → Jet} {h e k : ℝ} {s : ℂ} {δ : Jet}
    (ha : ∀ᶠ i in l, accepts (a i) (b i) (u i) (r i) (D i))
    (hh : Tendsto a l (𝓝 h)) (he : Tendsto b l (𝓝 e)) (hs : Tendsto u l (𝓝 s))
    (hk : Tendsto r l (𝓝 k)) (hd : Tendsto D l (𝓝 δ)) :
    accepts h e s k δ := by
  have hc := closed (P := ℝ × ℝ × ℂ × ℝ × Jet) continuous_fst continuous_snd.fst
    continuous_snd.snd.fst continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd
  exact hc.mem_of_tendsto (hh.prodMk_nhds (he.prodMk_nhds (hs.prodMk_nhds
    (hk.prodMk_nhds hd)))) ha

end CriticalAMO.RotationJet
