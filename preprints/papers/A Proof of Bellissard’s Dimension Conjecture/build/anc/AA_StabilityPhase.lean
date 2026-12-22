module

public import AA_StabilityUniform

/-! # Parameter and phase estimates on the logarithmic cover -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy GaussianEnd
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {p : Point} {h : ℝ} {F : Germ} {z : ℂ}

theorem data_dist (p q : Point) : dist (data p) (data q) = dist p q := by
  rw [← isom.dist_eq p q]
  simp [data,Orientation.params,dist_eq_norm,← mul_sub,← Complex.ofReal_sub]

theorem data_cont : Continuous data :=
  (Isometry.of_dist_eq data_dist).continuous

theorem phase_cont : Continuous phase := by unfold phase; fun_prop

def phaseFrame (F : Germ) (p : Point) (z : ℂ) := F (data p) (phase z)

theorem local_of_lip {A : Point → Family}
    (hd : ContinuousAt (fun w => A p w) z) (K : ℝ≥0)
    (he : ∀ᶠ q : (Point × Point) × ℂ in 𝓝 ((p,p),z),
      dist (A q.1.1 q.2) (A q.1.2 q.2) ≤ (K:ℝ)*dist q.1.1 q.1.2) :
    Local p z A := by
  refine ⟨?_,K,he⟩
  have h₁ : ContinuousAt (fun q : Point × ℂ => ((q.1,p),q.2)) (p,z) := by fun_prop
  have h₂ : ContinuousAt (fun q : Point × ℂ => (K:ℝ)*dist q.1 p + dist (A p q.2) (A p z))
      (p,z) := ContinuousAt.add (by fun_prop)
        ((hd.comp (x := (p,z)) continuousAt_snd).dist continuousAt_const)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h₁.eventually he,h₂.eventually_lt continuousAt_const
    (show (K:ℝ)*dist p p + dist (A p z) (A p z) < ε by simpa)] with q h h'
  exact (dist_triangle _ (A p q.2) _).trans_lt ((add_le_add_left h _).trans_lt h')

theorem local_phase (a : EndParam.Germ (data p) h F) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ z.im → Local p z (phaseFrame F) := by
  obtain ⟨K,hK⟩ := a.lip
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_ball.eventually_iff.mp hK
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (phase_tendsto.eventually
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hδ))))
  have he : ∀ᶠ w : ℂ in 𝓝 0,
      ∀ i j, AnalyticAt ℂ (fun t => F (data p) t i j) w :=
    (show ContinuousAt (fun t => (data p,t)) (0:ℂ) by fun_prop).eventually a.analytic
  obtain ⟨S,hS⟩ := eventually_atTop.mp (eventually_comap.mp
    (phase_tendsto.eventually (he.filter_mono nhdsWithin_le_nhds)))
  refine ⟨max R S,fun z hz => local_of_lip ?_ K ?_⟩
  · have ha : AnalyticAt ℂ (F (data p)) (phase z) :=
      AnalyticAt.pi (f := fun i t => F (data p) t i) fun i =>
        AnalyticAt.pi (f := fun j t => F (data p) t i j)
          (hS _ (max_le_iff.mp hz).2 z rfl i)
    exact ha.continuousAt.comp (f := phase) phase_cont.continuousAt
  let g := fun q : (Point × Point) × ℂ => ((data q.1.1,data q.1.2),phase q.2)
  have hc : Continuous g :=
    ((data_cont.comp (continuous_fst.comp continuous_fst)).prodMk
      (data_cont.comp (continuous_snd.comp continuous_fst))).prodMk (phase_cont.comp continuous_snd)
  have hx : g ((p,p),z) ∈ Metric.ball ((data p,data p),(0:ℂ)) δ := by
    simpa [g,Prod.dist_eq,hδ] using hR _ (max_le_iff.mp hz).1 z rfl
  filter_upwards [hc.continuousAt.eventually (Metric.isOpen_ball.eventually_mem hx)] with q hq
  have ht := hδ' hq
  simp only [g,data_dist] at ht
  rw [dist_eq_norm]
  exact ht

end CriticalAMO.Stability
