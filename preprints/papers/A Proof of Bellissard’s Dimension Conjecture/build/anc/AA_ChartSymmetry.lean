module

public import AA_ChartHalfShift

/-! # Sign and reciprocal on the ordinary/ordinary overlap (U47)

This identity gives the real-axis input of the reflection argument
without any continuity in the chosen lifts or their parameters.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartGraph
open Filter SmoothCylinder ChartTransition
open scoped Topology Matrix.Norms.Elementwise

variable {h : ℝ} {p q q' : ℂ × ℝ}

theorem reciprocal (hp : ChartGraph h p (.inl q)) (hp' : ChartGraph h (-p) (.inl q'))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : q.1 * q'.1 = half h 1 := by
  obtain ⟨_,_,_,c,hs,-,h₀,rfl,hc⟩ := hp
  obtain ⟨_,_,_,d,hs',-,h₀',he,hc'⟩ := hp'
  obtain ⟨_,_,a⟩ := ChartChoice.signed c d hd hs hs' h₀ h₀' he.symm
  obtain ⟨_,_,_,_,_,-,u,rfl⟩ := hc
  obtain ⟨_,_,_,_,_,hv,v,rfl⟩ := hc'
  exact a.reciprocal hh hv u v

theorem reciprocal_change (hp : ChartGraph h p (.inl q)) (hp' : ChartGraph h (-p) (.inl q'))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : q.1 ≠ 0 ∧ change (half h 1) q = q' := by
  have hs : surface q' := by
    obtain ⟨_,_,_,_,_,_,_,_,hv⟩ := hp'
    exact hv.surface
  exact (overlap_graph (half_ne h 1) q q' hs).mp (hp.reciprocal hp' hh hd)

theorem reciprocal_sq (hp : ChartGraph h p (.inl q)) (hp' : ChartGraph h (-p) (.inl q'))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : ‖q.1‖^2 * ‖q'.1‖^2 = 1 := by
  rw [← mul_pow,← norm_mul,hp.reciprocal hp' hh hd]
  simp [half,Complex.norm_exp]

theorem reciprocal_k {u u' : ℂ} {k k' E E' : ℝ}
    (hp : ChartGraph h p (.inl (u*(Complex.I*k),E)))
    (hp' : ChartGraph h (-p) (.inl (u'*(Complex.I*k'),E')))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1) :
    k^2 * k'^2 = 1 := by
  simpa [norm_mul,hu,hu',sq_abs] using hp.reciprocal_sq hp' hh hd

theorem reciprocal_near {f : ℂ → ℂ} (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hf : ∀ᶠ x : ℝ in 𝓝 0, ∃ q, ChartGraph h (0,x) (.inl q) ∧
      f x = ((‖q.1‖ ^ 2 : ℝ) : ℂ)) :
    ∀ᶠ x : ℝ in 𝓝 0, f x * f (-x) = 1 := by
  have hn : Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0 : ℝ)
  filter_upwards [hf,hn.eventually hf] with x hu hv
  obtain ⟨q,hq,he⟩ := hu
  obtain ⟨q',hq',he'⟩ := hv
  have hb : ChartGraph h (-(0,x)) (.inl q') := by simpa using hq'
  rw [he,← Complex.ofReal_neg,he',← Complex.ofReal_mul,
    hq.reciprocal_sq hb hh hd,Complex.ofReal_one]

end CriticalAMO.Monodromy.ChartGraph
