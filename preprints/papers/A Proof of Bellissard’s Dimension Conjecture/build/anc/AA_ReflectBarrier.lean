module

public import AA_OuterBarrier
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Reduction of R9 to an analytic extension and real reciprocity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Barrier
open Complex Set Filter Monodromy
open scoped Topology ComplexConjugate

def domain := {z : ℂ | -1 < z.re}

def band := domain ∩ {z : ℂ | z.re < 1}

theorem convex_domain : Convex ℝ domain := convex_halfSpace_gt reLm.isLinear (-1)

theorem convex_band : Convex ℝ band := convex_domain.inter (convex_halfSpace_lt reLm.isLinear 1)

variable {f : ℂ → ℂ}

theorem id_axis {g : ℂ → ℂ} {U : Set ℂ} (hu : Convex ℝ U) (h₀ : 0 ∈ U)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (he : ∀ᶠ x : ℝ in 𝓝 0, f x = g x) : EqOn f g U := by
  have ht : Tendsto (ofReal : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hu.isPreconnected h₀
    (ht.frequently ((he.filter_mono nhdsWithin_le_nhds).frequently))

theorem mirror (hf : AnalyticOnNhd ℂ f domain)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, conj (f x) = f x) : EqOn (fun z => conj (f (conj z))) f domain := by
  refine id_axis convex_domain (by simp [domain]) ?_ hf (by simpa using hr)
  intro z hz
  have hc := hf (conj z) (by simpa [domain] using hz)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(continuous_conj.tendsto z).eventually hc.eventually_analyticAt] with w hw
  exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt

theorem reciprocal (hf : AnalyticOnNhd ℂ f domain)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, f x * f (-x) = 1) :
    EqOn (fun z => f z * f (-z)) (fun _ => 1) band := by
  refine id_axis convex_band (by simp [band,domain]) ?_ (fun _ _ => analyticAt_const) ?_
  · intro z hz
    have hz' : -z ∈ domain := by simpa [domain] using hz.2
    exact (hf z hz.1).mul ((hf (-z) hz').fun_comp analyticAt_id.neg)
  · simpa using hr

theorem imaginary_axis (hf : AnalyticOnNhd ℂ f domain)
    (hc : ∀ᶠ x : ℝ in 𝓝 0, conj (f x) = f x)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, f x * f (-x) = 1)
    (z : ℂ) (hz : z.re = 0) : ‖f z‖ = 1 := by
  have hb : z ∈ band := by simp [band,domain,hz]
  have he : conj z = -z := by apply Complex.ext <;> simp [hz]
  have h₁ : f z * f (-z) = 1 := reciprocal hf hr hb
  have h₂ : conj (f (conj z)) = f z := mirror hf hc hb.1
  rw [he] at h₂
  have hm : ‖f (-z)‖ = ‖f z‖ := by rw [← h₂,norm_conj]
  have h := congrArg norm h₁
  rw [norm_mul,hm,norm_one] at h
  nlinarith [norm_nonneg (f z)]

theorem r9 {h K : ℝ} {m : ℕ} (hh : 0 < h) (hu : h ≤ 1/8)
    (hf : AnalyticOnNhd ℂ f domain) (hK : 0 ≤ K)
    (hg : ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K*(1+‖z‖)^m)
    (hm : ∀ E : ℝ, -1 < E → ∃ q : Point, Step h (harper E).matrix q.matrix ∧
      f E = (q.k^2 : ℝ))
    (hr : ∀ᶠ x : ℝ in 𝓝 0, f x * f (-x) = 1)
    (x : ℝ) (hx : 0 ≤ x) :
    ‖f x‖ ≤ Real.exp (-(Real.log 2 * rate * min x 1 / h)) := by
  have hc : ∀ᶠ x : ℝ in 𝓝 0, conj (f x) = f x := by
    filter_upwards [lt_mem_nhds (show (-1:ℝ) < 0 by norm_num)] with y hy
    obtain ⟨_,_,he⟩ := hm y hy
    rw [he,conj_ofReal]
  have hd (z : ℂ) (hz : 0 ≤ z.re) : z ∈ domain := lt_of_lt_of_le (by norm_num : (-1:ℝ)<0) hz
  refine outer_barrier hh hu (fun z hz => (hf z (hd _ hz)).differentiableAt) hK hg
    (fun z hz => (imaginary_axis hf hc hr z hz).le) ?_ ?_ x hx
  · intro z hz
    have he : conj (f (conj z)) = f z := mirror hf hc (hd z hz)
    rw [star_def,← norm_conj (f (conj z)),he]
  · intro E hE
    obtain ⟨q,H,he⟩ := hm E (by linarith)
    exact ⟨q,H,by rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]⟩

end CriticalAMO.Barrier
