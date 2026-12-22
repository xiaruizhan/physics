module

public import AA_FrameFredholm
public import AA_FrameSection
public import AA_PotentialInfinity

/-! # Gluing holomorphic sections by the compact Cauchy operator -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open MeasureTheory Metric Set Filter Topology CauchyCut Tangent Matrix MoreraLimit
open scoped Matrix.Norms.Elementwise
open Complex (I)

theorem continuous_smooth {f : ℂ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (r : ℝ) : Continuous (smooth f r) := by
  have hc : Continuous (fun t => (mass r t : ℂ)) := Complex.continuous_ofReal.comp
    (continuous_mass r)
  have he := hs.continuous_convolution_left (ContinuousLinearMap.mul ℂ ℂ)
    hf (hc.locallyIntegrable (μ := volume))
  have h : smooth f r = convolution f (fun t => (mass r t : ℂ))
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
    ext x : 1
    rw [smooth,convolution_mul]
    exact integral_congr_ae (.of_forall fun t => mul_comm _ _)
  exact h.symm ▸ he

namespace Problem
variable {p : Problem} {c : Col} {u : p.Space}

theorem approx_deriv (c : Col) (u : p.Space) (i : Fin 2) (n : ℕ) (x : ℂ) :
    HasFDerivAt (fun z => p.approx c u n z i)
      (∫ t, dterm (p.rhs u i) (rad n) x t) x :=
  (pot_deriv (p.rhs_cont u i) (p.rhs_compact u i) _ x).const_add _

theorem approx_dbar (c : Col) (u : p.Space) (i : Fin 2) (n : ℕ) :
    dbar (fun x => p.approx c u n x i) =
      fun x => 2 * I * smooth (p.rhs u i) (rad n) x := by
  funext x
  have he := pot_dbar (p.rhs_cont u i) (p.rhs_compact u i) (rad n) x
  rw [(pot_deriv (p.rhs_cont u i) (p.rhs_compact u i) (rad n) x).fderiv] at he
  rw [MoreraLimit.dbar,(approx_deriv c u i n x).fderiv]
  exact he

theorem approx_uniform (c : Col) (u : p.Space) (i : Fin 2) :
    TendstoUniformly (fun n x => p.approx c u n x i) (fun x => p.extend c u x i) atTop := by
  have h := potential_limit (p.rhs_cont u i) (p.rhs_compact u i)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn x
  rw [extend,approx,dist_add_left]
  exact hn x

theorem Solution.dbar_uniform (h : p.Solution c u) (i : Fin 2) :
    TendstoUniformly (fun n => dbar (fun x => p.approx c u n x i))
      (fun x => -(p.A x *ᵥ p.extend c u x) i) atTop := by
  have he := smooth_limit (p.rhs_cont u i) (p.rhs_compact u i)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp he (ε/2) (half_pos hε)] with n hn x
  rw [approx_dbar,← h.force i x]
  simp only [dist_eq_norm,← mul_sub,norm_mul,Complex.norm_I,mul_one]
  have hn' := hn x
  rw [dist_eq_norm] at hn'
  norm_num
  linarith

theorem Solution.chart (h : p.Solution c u) {U : Set ℂ} {B : ℂ → Mat}
    (hU : IsOpen U) (hB : DifferentiableOn ℝ B U)
    (hD : ContinuousOn (dbar B) U)
    (ha : ∀ z ∈ U, dbar B z = B z * p.A z) :
    DifferentiableOn ℂ (fun z => B z *ᵥ p.extend c u z) U := by
  apply differentiableOn_mulVec_components (l := atTop) (V := p.approx c u) hU hB hD ha
  · exact fun i => .of_forall fun n =>
      (show Differentiable ℝ (fun z => p.approx c u n z i) from
        fun z => (approx_deriv c u i n z).differentiableAt).differentiableOn
  · intro i
    refine .of_forall fun n => ?_
    rw [approx_dbar]
    exact (continuous_const.mul (continuous_smooth (p.rhs_cont u i) (p.rhs_compact u i) _)).continuousOn
  · exact fun i _ _ _ => (approx_uniform c u i).tendstoUniformlyOn
  · exact fun i _ _ _ => (h.dbar_uniform i).tendstoUniformlyOn

open FrameSection

def Adapts (p : Problem) (a : Atlas) : Prop :=
  ∀ z, ∃ U : Set ℂ, z ∈ U ∧ IsOpen U ∧ DifferentiableOn ℝ (a.B z) U ∧
    ContinuousOn (MoreraLimit.dbar (a.B z)) U ∧
    ∀ w ∈ U, MoreraLimit.dbar (a.B z) w = a.B z w * p.A w

theorem Solution.regular (h : p.Solution c u) {a : Atlas} (ha : p.Adapts a) :
    Regular a (p.extend c u) := by
  intro z
  obtain ⟨U,hz,ho,hB,hD,hA⟩ := ha z
  exact (h.chart ho hB hD hA).analyticAt (ho.mem_nhds hz)

def EndValue (v : ℂ → Col) (c : Col) : Prop :=
  ∃ g : ℂ → Col, AnalyticAt ℂ g 0 ∧ g 0 = c ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w⁻¹ = g w

theorem endValue_extend (c : Col) (u : p.Space) : EndValue (p.extend c u) c := by
  refine ⟨fun z i => c i + atInfinity (p.rhs u i) z,?_,?_,?_⟩
  · apply AnalyticAt.pi (f := fun i z => c i + atInfinity (p.rhs u i) z)
    intro i
    exact analyticAt_const.add (analyticAt_infinity (p.rhs_cont u i) (p.rhs_compact u i))
  · funext i
    simp
  · filter_upwards [self_mem_nhdsWithin] with w hw
    funext i
    rw [extend,atInfinity_ne _ (show w ≠ 0 from hw)]

/-- The two possible outcomes on a rank-two bundle, written in the smooth
reference frame. In the singular case the finite divisor has already been removed. -/
theorem section_alternative {a : Atlas} (ha : p.Adapts a) :
    (∃ v : ℂ → Col, ∃ n : ℕ, Regular a v ∧ (∀ z, v z ≠ 0) ∧
      1 ≤ n ∧ OrderAtInfinity v n) ∨
    (∀ c : Col, ∃ v : ℂ → Col, Regular a v ∧ EndValue v c) := by
  rcases p.alternative with ⟨u,hu,hne⟩|h
  · have hn : ∃ z, p.extend 0 u z ≠ 0 := by
      by_contra! h
      exact hu.nonzero hne (funext h)
    obtain ⟨_,v,n,_,_,hv,hnv,hn,hi⟩ :=
      (hu.regular ha).normalize hn (endValue_extend 0 u)
    exact .inl ⟨v,n,hv,hnv,hn,hi⟩
  · right
    intro c
    obtain ⟨u,hu⟩ := h c
    exact ⟨p.extend c u,hu.regular ha,endValue_extend c u⟩

end Problem
end CriticalAMO.Frame
