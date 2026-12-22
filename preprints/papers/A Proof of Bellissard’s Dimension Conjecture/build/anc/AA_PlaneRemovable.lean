module

public import AA_PlaneDeck

/-! # Isolated exceptions to the planar open mapping property -/

@[expose] public section
noncomputable section
namespace CriticalAMO.PlaneWind
open Metric Set Function LabelLattice Filter
open scoped Topology

variable {F : P → P} {x : P} {r : ℝ}

theorem rank_plane : 1 < Module.rank ℝ P :=
  Module.one_lt_rank_of_one_lt_finrank (by simp [P,Module.finrank_prod])

theorem locally_open (hc : Continuous F) (hi : ∃ s ∈ 𝓝 x, InjOn F s)
    {U : Set P} (hu : U ∈ 𝓝 x) : F '' U ∈ 𝓝 (F x) := by
  obtain ⟨s,hs,hj⟩ := hi
  let e := Complex.equivRealProdCLM.toHomeomorph
  let g := e.symm ∘ F ∘ e
  have hg : Continuous g := e.symm.continuous.comp (hc.comp e.continuous)
  have hn : e ⁻¹' (s ∩ U) ∈ 𝓝 (e.symm x) :=
    e.continuous.continuousAt.preimage_mem_nhds (by simpa using inter_mem hs hu)
  have ht : InjOn g (e ⁻¹' (s ∩ U)) := fun _ ha _ hb he =>
    e.injective (hj ha.1 hb.1 (e.symm.injective he))
  have h := e.isOpenMap.image_mem_nhds (image_nhds hn hg.continuousOn ht)
  simp only [g,Function.comp_apply,Homeomorph.apply_symm_apply] at h
  refine mem_of_superset h ?_
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  exact ⟨e z,hz.2,(e.apply_symm_apply _).symm⟩

theorem fill (hc : Continuous F) (hr : 0 < r)
    (hi : ∀ z ∈ closedBall x r, z ≠ x → (F z ≠ F x ∧ ∃ s ∈ 𝓝 z, InjOn F s)) :
    F '' closedBall x r ∈ 𝓝 (F x) := by
  let D := F '' closedBall x r
  have hD : IsClosed D := ((isCompact_closedBall _ _).image hc).isClosed
  have hS := ((isCompact_sphere x r).image hc).isClosed
  have hn : F x ∈ (F '' sphere x r)ᶜ := by
    rintro ⟨z,hz,he⟩
    exact (hi z (sphere_subset_closedBall hz)
      (fun hz' => hr.ne (by simpa [hz'] using mem_sphere.mp hz))).1 he
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hS.isOpen_compl.mem_nhds hn)
  have hf (z) (hz : z ∈ D) (ht : z ∈ ball (F x) ε) (hne : z ≠ F x) :
      z ∈ interior D := by
    obtain ⟨w,hw,rfl⟩ := hz
    have hw' := (mem_closedBall.mp hw).lt_of_ne (fun he => hs ht ⟨w,mem_sphere.mpr he,rfl⟩)
    exact mem_interior_iff_mem_nhds.mpr (locally_open hc (hi w hw (ne_of_apply_ne _ hne)).2
      (mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr hw')) ball_subset_closedBall))
  refine mem_of_superset (ball_mem_nhds (F x) hε) ?_
  intro y hy
  by_cases h : y = F x
  · exact ⟨x,mem_closedBall_self hr.le,h.symm⟩
  let d := dist y (F x)
  have hd : 0 < d := dist_pos.mpr h
  have hd' : d < ε := mem_ball.mp hy
  have ha (w) (hw : w ∈ sphere (F x) d) : w ∈ ball (F x) ε ∧ w ≠ F x :=
    ⟨mem_ball.mpr ((mem_sphere.mp hw).trans_lt hd'),
      dist_pos.mp ((mem_sphere.mp hw).symm ▸ hd)⟩
  obtain ⟨v,hv⟩ := (isConnected_sphere rank_plane x hr.le).nonempty
  have hv' : ε ≤ dist (F v) (F x) := le_of_not_gt (fun hlt =>
    hs (mem_ball.mpr hlt) ⟨v,hv,rfl⟩)
  obtain ⟨w,hw,hw'⟩ := (convex_closedBall x r).isPreconnected.intermediate_value
    (mem_closedBall_self hr.le) (sphere_subset_closedBall hv)
    (hc.dist (continuous_const (y := F x))).continuousOn
    (show d ∈ Icc (dist (F x) (F x)) (dist (F v) (F x)) from
      ⟨by rw [dist_self]; exact hd.le,hd'.le.trans hv'⟩)
  have hm : F w ∈ sphere (F x) d := mem_sphere.mpr hw'
  have ht : sphere (F x) d ⊆ interior D :=
    (isPreconnected_sphere rank_plane _ _).subset_of_closure_inter_subset isOpen_interior
      ⟨F w,hm,hf _ ⟨w,hw,rfl⟩ (ha _ hm).1 (ha _ hm).2⟩
      (fun z hz => hf z (closure_minimal interior_subset hD hz.1) (ha _ hz.2).1 (ha _ hz.2).2)
  exact interior_subset (ht (mem_sphere.mpr rfl))

end CriticalAMO.PlaneWind
