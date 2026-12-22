module

public import AA_GermNormalize
public import AA_ChartGermUnique

/-! # One half-plane of validity for all nearby inputs -/

@[expose] public section
noncomputable section
namespace CriticalAMO.EndParam
open Filter Set LaurentEnd Cohomology GaussianEnd
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {x : Data} {h : ℝ} {F : Data → ℂ → Mat}

theorem Germ.analytic (a : Germ x h F) :
    ∀ᶠ p : Data × ℂ in 𝓝 (x,0), ∀ i j, AnalyticAt ℂ (fun z => F p.1 z i j) p.2 := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  filter_upwards [(a.bound i j).diff.eventually_nhds] with p hp
  exact Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((show ContinuousAt (fun z => (p.1,z)) p.2 by fun_prop).eventually hp)

theorem Germ.lip (a : Germ x h F) :
    ∃ K : ℝ≥0, ∀ᶠ p : (Data × Data) × ℂ in 𝓝 ((x,x),0),
      ‖F p.1.1 p.2 - F p.1.2 p.2‖ ≤ (K:ℝ)*dist p.1.1 p.1.2 := by
  choose L hL using fun i j => (a.bound i j).lip
  let K := ∑ i, ∑ j, L i j
  have hK (i j : Fin 2) : L i j ≤ K :=
    (Finset.single_le_sum (f := L i) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, L i j) (fun _ _ => zero_le) (Finset.mem_univ i))
  refine ⟨K,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hL i))] with p hp
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [Matrix.sub_apply,← dist_eq_norm]
  exact (hp i j).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (hK i j)) dist_nonneg)


structure Zone (h : ℝ) (F : Data → ℂ → Mat) (p : Data) (R : ℝ) : Prop where
  norm : IsNormalized p.1 p.2.1 p.2.2 (rotation h) (F p)
  upper : OnUpper p.1 p.2.1 p.2.2 h R (GaussianEnd.upper (F p) h)

theorem Germ.zone (a : Germ x h F) (hh : 0 < h) :
    ∃ R : ℝ, ∀ᶠ p in 𝓝 x, Surface p → Zone h F p R := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_ball.eventually_iff.mp
    (a.analytic.and (a.det.and a.law))
  obtain ⟨R,hR⟩ := eventually_atTop.mp (eventually_comap.mp (phase_tendsto.eventually
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0:ℂ) hδ))))
  refine ⟨R,?_⟩
  filter_upwards [Metric.ball_mem_nhds x hδ,a.center] with p hp hc hM
  have hnear (z : ℂ) (hz : z ∈ Metric.ball (0:ℂ) δ) := hs
    (show (p,z) ∈ Metric.ball (x,0) δ by simpa [Prod.dist_eq] using And.intro hp hz)
  have hfar (z : ℂ) (hz : R ≤ z.im) := hnear (phase z) (hR _ hz z rfl)
  refine ⟨⟨(hnear 0 (Metric.mem_ball_self hδ)).1,hc,
    eventually_of_mem (Metric.ball_mem_nhds _ hδ) (fun z hz => (hnear z hz).2.1),?_⟩,
    fun z hz => analytic_upper h (hfar z hz).1,?_,
    fun z hz => upper_add hh.ne' ((hfar z hz).2.2 hM (phase_ne z)),
    fun z _ => upper_unit _ hh.ne' z⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds (0:ℂ) hδ)] with z hn hz
    exact (hnear z hz).2.2 hM hn
  intro z hz
  rw [GaussianEnd.upper, Matrix.det_mul,(hfar z hz).2.1,det_diag (gaussian_ne h z),mul_one]

end CriticalAMO.EndParam
