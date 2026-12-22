module

public import AA_ExteriorRay

/-! # Restoring the redundant Harper representative by continuity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors HalfShift.Chart Filter Set RotationJet.Energy
open AntiDecay (RealParams complexify)
open scoped Topology

variable {p : Point} {S : Set Params} {U : Set RealParams} {h K c : ℝ} {F : Params → ℂ}

/-- The chart graph is normalized by s = -1 on the Harper axis.
A continuous bound there extends to the second representative s = 1
by varying k through nonzero values on the same energy surface. -/
theorem restore (hc : ContinuousAt F p.params) (hu : U ∈ 𝓝 (realData p))
    (hb : ∀ v : Point, realData v ∈ U → (v.k = 0 → v.s = -1) → ‖F v.params‖ ≤ c) :
    ‖F p.params‖ ≤ c := by
  by_cases hn : p.k = 0 → p.s = -1
  · exact hb p (mem_of_mem_nhds hu) hn
  push Not at hn
  obtain ⟨hk,hs⟩ := hn
  have hs' : p.s = 1 := by
    have he : p.s^2 = 1 := by simpa [RealUpper.Surface,hk,sub_eq_zero] using p.surface
    exact (sq_eq_one_iff.mp he).resolve_right hs
  let v : ℝ → RealParams := fun t => (p.e,phase 1 p.e t,t)
  have hv : Continuous v := continuous_const.prodMk
    (((ct_s 1).comp (show Continuous (fun t : ℝ => (p.e,t)) by fun_prop)).prodMk
      continuous_id)
  have hv₀ : v 0 = realData p := by simp [v,phase,r,realData,hk,hs']
  have ht : Tendsto v (𝓝[≠] 0) (𝓝 (realData p)) :=
    hv₀ ▸ (hv.continuousAt.continuousWithinAt)
  have hF : Tendsto (fun t => ‖F (complexify (v t))‖) (𝓝[≠] 0) (𝓝 ‖F p.params‖) := by
    have hC : Continuous complexify := by unfold complexify; fun_prop
    exact (hc.tendsto.comp ((hC.tendsto _).comp ht)).norm
  have hr : Continuous (fun t : ℝ => r p.e t ^2) :=
    (ct_r.comp (show Continuous (fun t : ℝ => (p.e,t)) by fun_prop)).pow 2
  have hr₀ : r p.e 0 ^2 < 1 := by norm_num [r]
  apply le_of_tendsto hF
  filter_upwards [ht.eventually (show ∀ᶠ w in 𝓝 (realData p), w ∈ U from hu),
    ((hr.tendsto 0).eventually (gt_mem_nhds hr₀)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t hv' ht' hne
  obtain ⟨hs₀,hs₁⟩ := surface (ε:=1) (by norm_num) (x := p.e) (k := t) ht'.le
  exact hb ⟨p.e,phase 1 p.e t,t,hs₀,hs₁⟩ hv' (fun he => (hne he).elim)

end CriticalAMO.Monodromy.Exterior
