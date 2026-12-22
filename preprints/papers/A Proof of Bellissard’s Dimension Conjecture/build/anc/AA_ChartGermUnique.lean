module

public import AA_ChartInputUnique

/-! # Comparing two sealed constructions over the same input

The relative outer germ has a twisted rotation law. Circle comparison
kills its off-diagonal entries, and nonresonance kills every nonconstant
Taylor coefficient. This works before any chart is selected.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartChoice
open Matrix Filter Metric SmoothCylinder GaussianEnd RealUpper Cohomology
open Tangent (Mat)
open Complex (I)
open OrdinaryRigidity (gauge twist_diag sep diagonal_gauge)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' : ℝ} {s s' : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'} {J : Mat}

theorem rot_limit (h : ℝ) : Tendsto (fun z => rotation h * z) (𝓝 0) (𝓝 0) := by
  have hb : Continuous (fun z => rotation h * z) := by fun_prop
  simpa using hb.tendsto 0

/-- A nonconstant germ would have a first nonzero term of order n > 0;
its coefficient forces the resonance ηⁿ = 1. -/
theorem invariant_germ {f : ℂ → Mat} (hd : Gauss.SmallDivisor h) (hf : AnalyticAt ℂ f 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f (rotation h * z) = f z) :
    ∀ᶠ z in 𝓝 (0 : ℂ), f z = f 0 := by
  have ha : AnalyticAt ℂ (fun z => f z - f 0) 0 := hf.sub analyticAt_const
  by_contra hn
  obtain ⟨n,g,hg,hg₀,heq⟩ := ha.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (by simpa only [sub_eq_zero] using hn)
  have hp : 0 < n := by
    have hh := heq.self_of_nhds
    by_contra! hx
    simp [Nat.eq_zero_of_le_zero hx,hg₀.symm] at hh
  have hrot : ∀ᶠ z in 𝓝[≠] (0 : ℂ), rotation h ^ n • g (rotation h * z) = g z := by
    filter_upwards [he,heq.filter_mono nhdsWithin_le_nhds,
      ((rot_limit h).eventually heq).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
      with z hr hs ht hz
    rw [hr,hs,sub_zero,sub_zero,mul_pow,mul_comm (rotation h ^ n),mul_smul] at ht
    exact smul_right_injective _ (pow_ne_zero n (show z ≠ 0 from hz)) ht.symm
  have hc := hg.continuousAt.tendsto.comp (rot_limit h)
  have ha' : rotation h ^ n • g 0 = g 0 :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hc.const_smul (rotation h ^ n)).mono_left nhdsWithin_le_nhds)
      (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hrot
  exact nonresonant hd hp (sub_eq_zero.mpr
    (smul_left_injective ℂ hg₀ (ha'.trans (one_smul ℂ (g 0)).symm)))

def twist (z : ℂ) := Matrix.diagonal (gauge (-z))

theorem twist_det {z : ℂ} (hz : z ≠ 0) : (twist z).det = 1 := by
  rw [twist,diagonal_gauge,det_diag (neg_ne_zero.mpr hz)]

theorem twisted_germ {K : ℂ → Mat} (hd : Gauss.SmallDivisor h) (hk : AnalyticAt ℂ K 0)
    (ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), twist z * K z = K (rotation h * z) * twist z) :
    (∀ᶠ z in 𝓝 (0 : ℂ), K z = K 0) ∧
      ∀ a : ℂ, GaussianEnd.diag a * K 0 = K 0 * GaussianEnd.diag a := by
  have hl : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < 1 :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simp)
  obtain ⟨R,hR,hr⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hk.eventually_analyticAt.and (hl.and (eventually_nhdsWithin_iff.mp ht)))
  have hh : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ a : ℂ, GaussianEnd.diag a * K z =
      K z * GaussianEnd.diag a := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds (0 : ℂ) hR),
      self_mem_nhdsWithin] with z hz hn a
    have hw {w : ℂ} (he : ‖w‖ = ‖z‖) : w ∈ closedBall 0 R ∧ w ≠ 0 := by
      rw [mem_closedBall,dist_zero_right] at hz ⊢
      exact ⟨he.le.trans hz,norm_ne_zero_iff.mp
        (he.trans_ne (norm_ne_zero_iff.mpr (show z ≠ 0 from hn)))⟩
    have hg := CriticalAMO.Frame.commutes (K := fun w => (K w)ᵀ)
      (d := fun w => gauge (-w)) (z := z) (norm_rotation h)
      (fun i j w h => (differentiableAt_pi.mp
        (differentiableAt_pi.mp (hr (hw (by simpa [mem_sphere] using h)).1).1.differentiableAt j)
          i).continuousAt.continuousWithinAt)
      (fun w he => sep (hw he).2 (hr (hw he).1).2.1)
      (fun w he => by
        have h₀ := (hr (hw he).1).2.2 (hw he).2
        simpa only [twist,transpose_mul,diagonal_transpose] using
          congrArg Matrix.transpose h₀.symm) (gauge a)
    rw [← diagonal_gauge]
    simpa only [transpose_mul,diagonal_transpose,transpose_transpose] using
      congrArg Matrix.transpose hg.symm
  have hconst : ∀ᶠ z in 𝓝 0, K z = K 0 := by
    apply invariant_germ hd hk
    filter_upwards [ht,hh,self_mem_nhdsWithin] with z hz hc hn
    have he := hc (-z)
    rw [← diagonal_gauge] at he
    change twist z * K z = K z * twist z at he
    have hx := congrArg (fun M : Mat => M * (twist z)⁻¹) (hz.symm.trans he)
    simpa only [mul_assoc,mul_nonsing_inv _ (by rw [twist_det hn]; exact isUnit_one :
      IsUnit (twist z).det),mul_one] using hx
  obtain ⟨z,hz,hz'⟩ := (hh.and (hconst.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨hconst,by rwa [hz'] at hz⟩

def GermLaw (h : ℝ) (M F : ℂ → Mat) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ), M z * F z = F (rotation h*z) * twist z

def Diag (R : Mat) : Prop := ∀ a : ℂ, GaussianEnd.diag a * R = R * GaussianEnd.diag a

/-- This also applies when G(z) = J * F'(-z): no normalization
at the origin or choice of sign for the input is required. -/
theorem relative_germ {F G M : ℂ → Mat} (hd : Gauss.SmallDivisor h)
    (hf : AnalyticAt ℂ F 0) (hg : AnalyticAt ℂ G 0)
    (hf₀ : (F 0).det ≠ 0) (hg₀ : (G 0).det ≠ 0)
    (hF : GermLaw h M F) (hG : GermLaw h M G) :
    ∃ R : Mat, R.det ≠ 0 ∧ Diag R ∧ ∀ᶠ z in 𝓝 (0 : ℂ), G z = F z * R := by
  let K (z : ℂ) := (F z)⁻¹ * G z
  have hk : AnalyticAt ℂ K 0 :=
    analytic_matrix_mul (ChartTransition.inverse_analytic hf hf₀) hg
  have hu : ∀ᶠ z in 𝓝 (0 : ℂ), IsUnit (F z).det := by
    simp only [isUnit_iff_ne_zero]
    exact (ChartTransition.det_analytic hf).continuousAt.eventually_ne hf₀
  have he : ∀ᶠ z in 𝓝 (0 : ℂ), G z = F z * K z := by
    filter_upwards [hu] with z hz
    simp only [K,← mul_assoc,mul_nonsing_inv _ hz,one_mul]
  have ht : ∀ᶠ z in 𝓝[≠] (0 : ℂ), twist z * K z = K (rotation h*z) * twist z := by
    filter_upwards [hF,hG,he.filter_mono nhdsWithin_le_nhds,
      ((rot_limit h).eventually (hu.and he)).filter_mono nhdsWithin_le_nhds]
      with z hp hq hz hw
    rw [hz,hw.2,← mul_assoc,hp] at hq
    have hh := congrArg (fun T : Mat => (F (rotation h*z))⁻¹ * T) hq
    simpa only [← mul_assoc,nonsing_inv_mul _ hw.1,one_mul] using hh
  obtain ⟨hc,hdiag⟩ := twisted_germ hd hk ht
  refine ⟨K 0,by simp [K,det_mul,hf₀,hg₀],hdiag,?_⟩
  filter_upwards [he,hc] with z hz hc
  rw [hz,hc]

def edge (e : ℝ) (s : ℂ) (k : ℝ) (ξ : ℂ) :=
  (base k)⁻¹ * LaurentEnd.transfer e s (I*k) ξ * base k

theorem outer_law (c : Construction h e s k) :
    GermLaw h (edge e s k) c.outer := by
  filter_upwards [c.germ_spec.equation] with z hz
  have hc : twist z * adjust k = adjust k * twist z := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twist,twist_diag,adjust,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
  rw [show !![-z,0;0,-1/z] = twist z from (twist_diag z).symm] at hz
  simp only [edge,Construction.outer,mul_assoc,← mul_assoc (base k) (base k)⁻¹,
    mul_nonsing_inv _ (base_unit k),one_mul]
  rw [← mul_assoc (LaurentEnd.transfer _ _ _ _),hz,mul_assoc,hc]

theorem relative_outer (c : Construction h e s k) (d : Construction h e' s' k')
    (hd : Gauss.SmallDivisor h) (hj : J.det ≠ 0)
    (hm : ∀ ξ, edge e s k ξ * J = J * edge e' s' k' ξ) :
    ∃ R : Mat, R.det ≠ 0 ∧ Diag R ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), J * d.outer z = c.outer z * R := by
  refine relative_germ (G := fun z => J * d.outer z) hd c.outer_analytic
    (analytic_matrix_mul analyticAt_const d.outer_analytic)
    (c.outer_det.self_of_nhds.trans_ne one_ne_zero)
    (by rw [det_mul,d.outer_det.self_of_nhds,mul_one]; exact hj) (outer_law c) ?_
  filter_upwards [outer_law d] with z hz
  rw [← mul_assoc,hm,mul_assoc,hz,mul_assoc]

theorem neg_zero_limit : Tendsto (fun z : ℂ => -z) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuous_neg.tendsto (0 : ℂ)).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact neg_ne_zero.mpr hz

/-- The symmetry on the other input exchanges the two signs in the
transfer law, without exchanging the two diagonal directions. -/
theorem relative_signed_germ (c : Construction h e s k) (d : Construction h e' s' k')
    (hd : Gauss.SmallDivisor h) (hj : J.det ≠ 0)
    (hm : ∀ ξ, edge e s k ξ * J = -(J * edge e' s' k' (-ξ))) :
    ∃ R : Mat, R.det ≠ 0 ∧ Diag R ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), J * d.outer (-z) = c.outer z * R := by
  have hg : AnalyticAt ℂ (fun z => d.outer (-z)) 0 :=
    d.outer_analytic.comp_of_eq (f := fun z => -z) (by fun_prop) neg_zero
  refine relative_germ (G := fun z => J * d.outer (-z)) hd c.outer_analytic
    (analytic_matrix_mul analyticAt_const hg)
    (c.outer_det.self_of_nhds.trans_ne one_ne_zero)
    (by rw [neg_zero,det_mul,d.outer_det.self_of_nhds,mul_one]; exact hj) (outer_law c) ?_
  filter_upwards [neg_zero_limit.eventually (outer_law d)] with z hz
  have ht : twist (-z) = -twist z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twist,gauge]
  rw [← mul_assoc,hm,neg_mul,mul_assoc,hz,ht,mul_neg,mul_neg,neg_neg,mul_neg,
    mul_assoc]

end CriticalAMO.Monodromy.ChartChoice
