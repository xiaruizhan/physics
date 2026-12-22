module

public import AA_StabilitySystem
public import AA_StabilityPhase

/-! # Pointwise and uniform estimates for the common two-ended gauges -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy SmoothCylinder RealUpper
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

variable {p : Point} {h Y : ℝ} {F : Germ} {z : ℂ} {A B : Point → Family}

theorem Local.reflect (a : Local p (conj z) A) :
    Local p z (fun q => Reflected.mirror (A q)) := by
  have hc : Continuous (fun q : Point × ℂ => (q.1,conj q.2)) := by fun_prop
  have hc' : Continuous (fun q : (Point × Point) × ℂ => (q.1,conj q.2)) := by fun_prop
  have hs : Isometry (fun M : Mat => M.map (starRingEnd ℂ)) := by
    apply Isometry.of_dist_eq
    intro X W
    rw [dist_eq_norm,dist_eq_norm,← Matrix.map_sub,Matrix.norm_map_eq _ _ Complex.norm_conj]
    exact map_sub (starRingEnd ℂ)
  obtain ⟨K,hK⟩ := a.lip
  have ht := a.cont.comp (x := (p,z)) (f := fun q : Point × ℂ => (q.1,conj q.2)) hc.continuousAt
  refine ⟨hs.continuous.continuousAt.comp (f := Function.uncurry A ∘ fun q : Point × ℂ =>
    (q.1,conj q.2)) ht,K,?_⟩
  filter_upwards [(hc'.tendsto ((p,p),z)).eventually hK] with q hq
  unfold Reflected.mirror
  rwa [hs.dist_eq]

theorem Local.eq (a : Local p z A) (he : ∀ᶠ w in 𝓝 z, ∀ q, A q w = B q w) :
    Local p z B := by
  obtain ⟨K,hK⟩ := a.lip
  refine ⟨a.cont.congr ?_,K,?_⟩
  · filter_upwards [continuousAt_snd.eventually he] with q hq
    exact hq _
  filter_upwards [hK,continuousAt_snd.eventually he] with q hq hx
  rwa [← hx,← hx]

theorem local_two (hY : 0 < Y) (a : ∀ w : ℂ, Y ≤ w.im → Local p w A) (hz : Y ≤ |z.im|) :
    Local p z (fun q => two (A q)) := by
  by_cases ht : 0 ≤ z.im
  · rw [abs_of_nonneg ht] at hz
    apply (a z hz).eq
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (hY.trans_le hz))] with w hw q
    exact (ite_eq_left (le_of_lt hw)).symm
  rw [abs_of_neg (not_le.mp ht)] at hz
  apply (a (conj z) (by rwa [Complex.conj_im])).reflect.eq
  filter_upwards [Complex.continuous_im.continuousAt.eventually
    (gt_mem_nhds (not_le.mp ht))] with w hw q
  exact (ite_eq_right (not_le.mpr hw)).symm

theorem local_upper (h : ℝ) (a : Local p z (phaseFrame F)) : Local p z (upper h F) := by
  have hc : ContinuousAt (fun w => GaussianEnd.diag (GaussianEnd.gaussian h w)) z := by
    have hg : ContinuousAt (GaussianEnd.gaussian h) z := by
      unfold GaussianEnd.gaussian GaussianEnd.exponent
      fun_prop
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [GaussianEnd.diag]
    all_goals first | exact hg | exact continuousAt_const | exact hg.inv₀ (GaussianEnd.gaussian_ne h z)
  exact (((param p z).smooth (cdBaseInv _)).mul (a.mul (independent p hc))).mul
    ((param p z).smooth (cdAdjust _))

theorem common (p : Point) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ F Y, 0 < Y ∧ (∀ᶠ q in 𝓝 p, Valid h Y F q) ∧
      ∀ z : ℂ, Y ≤ |z.im| → Local p z (ends h F) := by
  obtain ⟨F,a⟩ := EndParam.normalized (data p) hd
  obtain ⟨R,hR⟩ := a.zone hh
  obtain ⟨S,hS⟩ := local_phase a
  let Y := max 1 (max R S)
  have hy : 0 < Y := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨F,Y,hy,?_,fun z hz => local_two hy (fun w hw =>
    local_upper h (hS w ((le_max_right R S).trans ((le_max_right 1 _).trans hw)))) hz⟩
  filter_upwards [(data_cont.tendsto p).eventually hR] with q hq
  have b := hq q.surface
  have le : R ≤ Y := (le_max_left _ _).trans (le_max_right _ _)
  exact ⟨b.norm,fun z hz => b.upper.analytic _ (le.trans hz),
    fun z hz => b.upper.det _ (le.trans hz),fun z hz => b.upper.input _ (le.trans hz),
    fun z hz => b.upper.twist _ (le.trans hz)⟩

end CriticalAMO.Stability
