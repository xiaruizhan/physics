module

public import AA_HarperSamples

/-! # From relative samples to the real output and the R9 hypotheses

The same standard basis supplies the step, the intrinsic chart point
and the value of the scalar extension. No comparison of separately
chosen steps is needed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.HarperAnchors
open Filter Matrix SmoothCylinder RealUpper
open Tangent (Mat)
open Complex (I)
open ChartTransition (Standard inBasis)
open scoped Topology Matrix.Norms.Elementwise

variable {h E E' : ℝ} {s t : ℂ} {X : Mat}
  {c : Construction h E (-1) 0} {W : ℂ → Mat}

theorem real_output (hw : c.IsOrdinary W) (p : Standard c.D.F W E' s t X) :
    ∃ q : Point, Step h (harper E).matrix q.matrix ∧
      ChartGraph h (0,E) (.inl (q.s*(I*q.k),q.e)) ∧ -(t^2) = ((q.k^2 : ℝ) : ℂ) := by
  have ht : t = I*t.im := by apply Complex.ext <;> simp [p.imaginary]
  have hs : Surface E' s t.im := by
    unfold Surface
    rw [← ht]
    exact p.relation
  refine ⟨⟨E',s,t.im,p.unit,hs⟩,?_,?_,?_⟩
  · apply Step.input_basis
    refine ⟨inBasis c.D.F W X,1,0,X.det,.inl rfl,p.inv,p.entire,p.det,fun z => ?_,
      fun z => ?_⟩
    · rw [one_smul,p.input]
      rfl
    · rw [p.output,Complex.ofReal_zero,add_zero]
      change _ = _ * (raw E' s t.im (z/h))ᵀ
      rw [raw,← ht]
      rfl
  · exact ⟨E,-1,0,c,by simp,by simp [Surface],fun _ => rfl,by simp,
      W,E',s,t,X,hw,p,by simp [← ht]⟩
  · change -(t^2) = ((t.im^2 : ℝ) : ℂ)
    nth_rw 1 [ht]
    simp [mul_pow]

variable {C : ∀ E : ℝ, -1 < E → Construction h E (-1) 0}
    {V : ∀ E : ℝ, -1 < E → ℂ → Mat}
    (a : HarperAnchors h C V)
    (hv : ∀ (E : ℝ) (he : -1 < E), (C E he).IsOrdinary (V E he))
include a hv

theorem r8 (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ (g : ℂ → ℂ) (K : ℝ) (m : ℕ), AnalyticOnNhd ℂ g Barrier.domain ∧ 0 ≤ K ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ K*(1+‖z‖)^m) ∧
      (∀ E : ℝ, -1 < E → ∃ q : Point, Step h (harper E).matrix q.matrix ∧
        ChartGraph h (0,E) (.inl (q.s*(I*q.k),q.e)) ∧ g E = ((q.k^2 : ℝ) : ℂ)) ∧
      (∀ᶠ x : ℝ in 𝓝 0, g x * g (-x) = 1) := by
  obtain ⟨g,hg,he⟩ := a.height hv hh
  obtain ⟨K,m,hK,hb⟩ := hg.bound
  have hm (E : ℝ) (hp : -1 < E) :
      ∃ q : Point, Step h (harper E).matrix q.matrix ∧
        ChartGraph h (0,E) (.inl (q.s*(I*q.k),q.e)) ∧ g E = ((q.k^2 : ℝ) : ℂ) := by
    obtain ⟨E',s,t,X,p⟩ := ChartTransition.ordinary_standard (by simp)
      (by simp [Surface]) hh (C E hp).N (OrdinaryRigidity.framed (hv E hp)) (hv E hp)
    obtain ⟨q,hs,hc,hq⟩ := real_output (hv E hp) p
    exact ⟨q,hs,hc,(he E hp E' s t X p).trans hq⟩
  refine ⟨g,K,m,hg.analytic,hK,hb,hm,ChartGraph.reciprocal_near hh hd ?_⟩
  filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
  obtain ⟨q,-,hc,hq⟩ := hm x hx
  exact ⟨_,hc,by simpa [norm_mul,q.phase_unit,sq_abs] using hq⟩

theorem r9 (hh : 0 < h) (hu : h ≤ 1/8) (hd : Gauss.SmallDivisor h)
    (x : ℝ) (hx : 0 ≤ x) :
    ∃ q : Point, Step h (harper x).matrix q.matrix ∧
      ChartGraph h (0,x) (.inl (q.s*(I*q.k),q.e)) ∧
      q.k^2 ≤ Real.exp (-(Real.log 2 * Barrier.rate * min x 1 / h)) := by
  obtain ⟨g,K,m,hg,hK,hb,hm,hr⟩ := a.r8 hv hh hd
  have h := Barrier.r9 hh hu hg hK hb (fun E he => by
    obtain ⟨q,hs,-,heq⟩ := hm E he
    exact ⟨q,hs,heq⟩) hr x hx
  obtain ⟨q,hs,hc,he⟩ := hm x (by linarith)
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at h
  exact ⟨q,hs,hc,h⟩

end CriticalAMO.Monodromy.HarperAnchors
