module

public import AA_CenterGraph
public import AA_CycleDerivative
public import Mathlib.Analysis.Complex.RealDeriv

/-! # Trace-zero center curves suffice to control all local spectral secants -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet.Chart
open MeasureTheory Periodic ConeBridge Filter Set
open Complex (I)
open scoped Topology NNReal

variable {C : Chart} {r a b k h : ℝ} {L : ℝ≥0} {g : ℝ → ℝ}

/-- Derivative compatibility with the two actual parameter functions of
a chart. It is enough that this hold in the open part of the segment. -/
def Regular (C : Chart) (x k : ℝ) : Prop :=
  C.surface x k ∧ ∀ (f : ℝ → ℝ) (d : ℝ), f k = x → HasDerivAt f d k →
    HasDerivAt (fun y => (C.energy (f y) y : ℂ)) (C.de x k d) k ∧
    HasDerivAt (fun y => C.phase (f y) y) (C.ds x k d) k

/-- A single periodic orbit and a trace identity on an open interval,
with no derivative assumption on the trace or the period product. -/
structure TraceGraph (C : Chart) (L : ℝ≥0) (r : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop where
  lip : LipschitzOnWith L g (uIcc a b)
  diff : DifferentiableOn ℝ g (uIoo a b)
  regular : ∀ y ∈ uIoo a b, C.Regular (g y) y
  vanish : ∃ (q : ℕ) (p : ℕ → Circle), 0 < q ∧
    Set.InjOn p {i | i < q} ∧ (∀ i < q, rot r (p i) = p (i+1)) ∧ p q = p 0 ∧
    ∀ y ∈ uIoo a b,
      (leftProduct (F (C.energy (g y) y) (C.phase (g y) y) y ∘ p) q).trace = 0

theorem TraceGraph.model (hg : C.TraceGraph L r g a b) :
    SecantModelOn C.Center L r g a b := by
  refine ⟨hg.lip, hg.diff, fun y hy => ?_⟩
  obtain ⟨q, p, hq, hp, hr, hper, htr⟩ := hg.vanish
  obtain ⟨hS, hd⟩ := hg.regular y hy
  have hop := show uIoo a b ∈ 𝓝 y from isOpen_Ioo.mem_nhds hy
  obtain ⟨he, hs⟩ := hd g (deriv g y) rfl ((hg.diff y hy).differentiableAt hop).hasDerivAt
  have ht : HasDerivAt (fun v : ℝ => I*v) I y := by
    simpa using ((hasDerivAt_id' y).ofReal_comp.const_mul I)
  have hinv (i : ℕ) (_ : i < q) :
      N (C.energy (g y) y) (C.phase (g y) y) y (p i) *
      F (C.energy (g y) y) (C.phase (g y) y) y (p i) = 1 :=
    (inverse_products (z := z) (x := p i) hS.2 (Circle.coe_ne_zero _)).1
  obtain ⟨D,E,V,hc,hv⟩ := exists_laurent_cycle (z := z) (x := p)
    (G := N (C.energy (g y) y) (C.phase (g y) y) y) he hs ht hinv
    (Filter.eventually_of_mem hop htr)
  exact ⟨hS, q, p, D, E, V, hq, hp, hr, hper, hc, hv⟩

/-- Simultaneous approximation of two points on the same lifted leaf.
There is no comparison of the approximation error with a frequency gap. -/
def Approx (C : Chart) (L : ℝ≥0) (h u v a b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (r : ℝ) (g : ℝ → ℝ), C.TraceGraph L r g a b ∧
    |r - h| ≤ δ ∧ |g a - u| ≤ δ ∧ |g b - v| ≤ δ

theorem Approx.model {u v : ℝ} (hp : C.Approx L h u v a b) :
    ModelSecantApprox C.Center L h u v a b := by
  intro δ hδ
  obtain ⟨r, g, hg, he⟩ := hp δ hδ
  exact ⟨r, g, hg.model, he⟩

theorem Adapted.rigid_derivative {f : ℝ → ℝ}
    (hc : C.Adapted (f k) k) (hh : Irrational h)
    (hg : ∀ᶠ y in 𝓝[≠] k, C.Approx L h (f k) (f y) k y) :
    HasDerivAt f (deriv f k) k ∧ UniqueModelTangent C.Center h (f k) k (deriv f k) := by
  obtain ⟨d, hd⟩ := hc.rigid hh
  have hder := hd.hasDerivAt (hg.mono fun _ hy => hy.model)
  rw [hder.deriv]
  exact ⟨hder, hd⟩

/-- Relative error in the slope is obtained internally by choosing the
common trace-zero graph sufficiently close for each pair of endpoints. -/
theorem Adapted.nearby_secants {f : ℝ → ℝ} {β a b u v : ℕ → ℝ} {L' : ℝ≥0}
    (hc : C.Adapted (f k) k) (hh : Irrational h)
    (hg : ∀ᶠ y in 𝓝[≠] k, C.Approx L h (f k) (f y) k y)
    (hp : ∀ n, C.Approx L' (β n) (u n) (v n) (a n) (b n))
    (hne : ∀ n, a n ≠ b n) (hβ : Tendsto β atTop (𝓝 h))
    (ha : Tendsto a atTop (𝓝 k)) (hb : Tendsto b atTop (𝓝 k))
    (hu : Tendsto u atTop (𝓝 (f k))) :
    Tendsto (fun n => (v n - u n) / (b n - a n)) atTop (𝓝 (deriv f k)) :=
  UniqueModelTangent.tendsto_secants (hc.rigid_derivative hh hg).2 (fun n => (hp n).model) hne hβ ha hb hu

end CriticalAMO.RotationJet.Chart
