module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Interpolating all real samples at once

The net is indexed by finite sets of *samples*, not points. The map from
samples to parameters need not be injective. The bound is independent
of the finite set. This is a version of the normal-family argument that
does not assume any regularity of the data or choose a dense subset.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SampleLimit
open Metric Filter Set
open scoped Topology

variable {ι : Type*} {F : ι → ℂ → ℂ} {U : Set ℂ} {K : ℂ → ℝ}

theorem modulus (hU : IsOpen U) (hK : ContinuousOn K U)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ K z)
    {x : ℂ} (hx : x ∈ U) :
    ∃ L : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, dist (F i y) (F i x) ≤ L * dist y x := by
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨B,hB⟩ := (isCompact_closedBall x R).exists_bound_of_continuousOn (hK.mono hs)
  have hr : 0 < R/2 := by positivity
  refine ⟨B/(R/2),?_⟩
  filter_upwards [closedBall_mem_nhds x hr] with y hy i
  rw [dist_eq_norm,dist_eq_norm]
  have hsmall : closedBall x (R/2) ⊆ U :=
    (closedBall_subset_closedBall (by linarith : R/2 ≤ R)).trans hs
  apply Convex.norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (hd i).differentiableAt (hU.mem_nhds (hsmall hw))) _
    (convex_closedBall x (R/2)) (mem_closedBall_self hr.le) hy
  intro w hw
  have hc : closedBall w (R/2) ⊆ closedBall x R := by
    intro t ht
    apply mem_closedBall.mpr
    linarith [dist_triangle t w x,mem_closedBall.mp ht,mem_closedBall.mp hw]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    ((hd i).mono (closure_ball_subset_closedBall.trans (hc.trans hs))).diffContOnCl
  intro t ht
  have hm := hc (sphere_subset_closedBall ht)
  exact (hb i t (hs hm)).trans ((Real.le_norm_self _).trans (hB _ hm))

theorem normal (hU : IsOpen U) (hK : ContinuousOn K U)
    (hd : ∀ i, DifferentiableOn ℂ (F i) U) (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ K z)
    {l : Filter ι} [l.NeBot] {f : ℂ → ℂ}
    (h : ∀ z ∈ U, Tendsto (fun i => F i z) l (𝓝 (f z))) :
    DifferentiableOn ℂ f U := by
  suffices TendstoLocallyUniformlyOn F f l U from
    this.differentiableOn (Eventually.of_forall hd) hU
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨L,hL⟩ := modulus hU hK hd hb hx
  have hm : ∀ᶠ y in 𝓝 x, L * dist y x < ε/3 :=
    (show Continuous (fun y => L * dist y x) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by simp; positivity))
  have he := hL.and (hm.and (hU.eventually_mem hx))
  refine ⟨_,mem_nhdsWithin_of_mem_nhds he,?_⟩
  filter_upwards [(Metric.tendsto_nhds.mp (h x hx) (ε/3) (by positivity))] with i hi
  intro y hy
  obtain ⟨hy₁,hy₂,hy₃⟩ := hy
  have hf := le_of_tendsto ((h y hy₃).dist (h x hx)) (Eventually.of_forall hy₁)
  linarith [dist_triangle (f y) (f x) (F i y),dist_triangle (f x) (F i x) (F i y),
    dist_comm (F i x) (f x),dist_comm (F i y) (F i x),hy₁ i]

variable {P : Type*} [TopologicalSpace P] {S : Set P} {B : P → ℝ}
  {J : Type*} {p : J → P} {v : J → ℂ}

/-- One and the same extension works on all test curves. -/
theorem interpolate (hS : IsOpen S) (hB : ContinuousOn B S) (hp : ∀ j, p j ∈ S)
    {G : Finset J → P → ℂ}
    (hb : ∀ i, ∀ x ∈ S, ‖G i x‖ ≤ B x)
    (he : ∀ i, ∀ j ∈ i, G i (p j) = v j) :
    ∃ g : P → ℂ, (∀ x ∈ S, ‖g x‖ ≤ B x) ∧ (∀ j, g (p j) = v j) ∧
      ∀ γ : ℂ → P, Continuous γ →
        (∀ i, DifferentiableOn ℂ (G i ∘ γ) (γ ⁻¹' S)) →
        DifferentiableOn ℂ (g ∘ γ) (γ ⁻¹' S) := by
  classical
  let u := Ultrafilter.of (atTop : Filter (Finset J))
  have lim (x : P) : ∃ w : ℂ, x ∈ S →
      Tendsto (fun i => G i x) (u : Filter (Finset J)) (𝓝 w) := by
    by_cases hx : x ∈ S
    · obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : ℂ) (B x)).ultrafilter_le_nhds'
        (Ultrafilter.map (fun i => G i x) u) (Ultrafilter.mem_map.mpr
          (Eventually.of_forall fun i => mem_closedBall.mpr (by
            rw [dist_zero_right]
            exact hb i x hx)))
      rw [Ultrafilter.coe_map] at hw
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose g hg using lim
  refine ⟨g,fun x hx => le_of_tendsto (hg x hx).norm
    (Eventually.of_forall fun i => hb i x hx),?_,?_⟩
  · intro j
    apply tendsto_nhds_unique (hg (p j) (hp j))
    apply tendsto_const_nhds.congr'
    apply Eventually.filter_mono (Ultrafilter.of_le atTop)
    filter_upwards [eventually_ge_atTop ({j} : Finset J)] with i hi
    exact (he i j (hi (Finset.mem_singleton_self _))).symm
  intro γ hγ hd
  exact normal (hS.preimage hγ) (hB.comp hγ.continuousOn (mapsTo_preimage _ _))
    hd (fun i z hz => hb i _ hz) (fun z hz => hg _ hz)

theorem holomorphic (hU : IsOpen U) (hK : ContinuousOn K U)
    {p : J → ℂ} (hp : ∀ j, p j ∈ U)
    (hi : ∀ i : Finset J, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
      (∀ z ∈ U, ‖f z‖ ≤ K z) ∧ ∀ j ∈ i, f (p j) = v j) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ K z) ∧
      ∀ j, f (p j) = v j := by
  choose G hd hb he using hi
  obtain ⟨f,hf,heq,ha⟩ := interpolate hU hK hp hb he
  exact ⟨f,(ha id continuous_id hd).analyticOnNhd hU,hf,heq⟩

end CriticalAMO.SampleLimit
