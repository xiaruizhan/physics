module

public import AA_SealCylinder
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # One analytic end in a real basis determines both seams

The lower reference solution is obtained by entrywise reflection of the
upper solution.  The final smooth frame agrees with these solutions in
small end disks.  Reflection is required there, not on the intervening
smooth cylinder.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder.Reflected
open Filter Matrix
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {h R : ℝ} {M U : ℂ → Mat} {z : ℂ}

def radius (h R : ℝ) := Real.exp (-(2*π*(R/h)))

theorem radius_pos (h R : ℝ) : 0 < radius h R := Real.exp_pos _

theorem norm_project (h : ℝ) (z : ℂ) : ‖project h z‖ = radius h z.im := by
  rw [project, GaussianEnd.norm_phase, Complex.div_ofReal_im]
  rfl

theorem project_lt_iff (hh : 0 < h) :
    ‖project h z‖ < radius h R ↔ R < z.im := by
  rw [norm_project, radius, radius, Real.exp_lt_exp, neg_lt_neg_iff,
    mul_lt_mul_iff_right₀ Real.two_pi_pos, div_lt_div_iff_of_pos_right hh]

theorem norm_project_unit (h : ℝ) (z : ℂ) : ‖project h (z+1)‖ = ‖project h z‖ := by
  simp [norm_project]

theorem norm_project_conj (h : ℝ) (z : ℂ) :
    ‖project h (conj z)‖ = ‖(project h z)⁻¹‖ := by
  rw [norm_project, norm_inv, norm_project, Complex.conj_im]
  simp [radius,neg_div,Real.exp_neg]

def mirror (U : ℂ → Mat) (z : ℂ) : Mat := (U (conj z)).map (starRingEnd ℂ)

theorem mirror_conj (U : ℂ → Mat) (z : ℂ) :
    mirror U (conj z) = (U z).map (starRingEnd ℂ) := by
  simp [mirror]

theorem mirror_analytic (hu : AnalyticAt ℂ U (conj z)) :
    AnalyticAt ℂ (mirror U) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually hu.eventually_analyticAt]
    with w hw
  refine differentiableAt_pi.mpr fun i => differentiableAt_pi.mpr fun j => ?_
  have h := differentiableAt_pi.mp (differentiableAt_pi.mp hw.differentiableAt i) j
  exact differentiableAt_star_conj_iff.mpr h

theorem mirror_det (hu : (U (conj z)).det = 1) : (mirror U z).det = 1 := by
  change ((starRingEnd ℂ).mapMatrix (U (conj z))).det = 1
  rw [← RingHom.map_det,hu,map_one]

theorem mirror_shift (hr : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z)
    (hu : U (conj z+h) = M (conj z)*U (conj z)) :
    mirror U (z+h) = M z * mirror U z := by
  rw [mirror, map_add, Complex.conj_ofReal, hu, Matrix.map_mul, hr,mirror]

theorem lower_end (hr : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z)
    (hU : EndFrame .zero h R M U) : EndFrame .infinity h R M (mirror U) := by
  have hc (w : ℂ) (hw : ‖Pole.infinity.phase h w‖ < R) :
      ‖Pole.zero.phase h (conj w)‖ < R := by
    rw [Pole.phase_zero,norm_project_conj]
    exact hw
  exact ⟨fun w hw => mirror_analytic (hU.analytic _ (hc w hw)),
    fun w hw => mirror_det (hU.det _ (hc w hw)),
    fun w hw => mirror_shift hr (hU.shift _ (hc w hw))⟩

/-- The hypotheses on the upper half-plane in the fixed real basis. -/
def Upper (h R : ℝ) (M U : ℂ → Mat) : Prop :=
  ∀ z : ℂ, R ≤ z.im → AnalyticAt ℂ U z ∧ (U z).det = 1 ∧
    U (z+h) = M z * U z ∧ U (z+1) = U z * !![-project h z,0;0,-1/project h z]

theorem upper_end (hh : 0 < h) (hu : Upper h R M U) :
    EndFrame .zero h (radius h R) M U := by
  have h₀ (w : ℂ) (hw : ‖Pole.zero.phase h w‖ < radius h R) :=
    hu w ((project_lt_iff hh).mp hw).le
  exact ⟨fun w hw => (h₀ w hw).1,fun w hw => (h₀ w hw).2.1,fun w hw => (h₀ w hw).2.2.1⟩

theorem both_ends (hh : 0 < h) (hr : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z)
    (hu : Upper h R M U) :
    EndFrame .zero h (radius h R) M U ∧ EndFrame .infinity h (radius h R) M (mirror U) :=
  ⟨upper_end hh hu,lower_end hr (upper_end hh hu)⟩

theorem top_identities (hh : 0 < h) (hu : Upper h R M U)
    (D : Sealed h M U (mirror U)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖project h z‖ < δ →
      D.F.E (z+1) = D.F.E z * !![-project h z,0;0,-1/project h z] ∧
      D.F.E (conj z) = (D.F.E z).map (starRingEnd ℂ) := by
  refine ⟨min D.δ (radius h R),lt_min D.pos (radius_pos h R),fun z hz => ?_⟩
  obtain ⟨hd,hr⟩ := lt_min_iff.mp hz
  rw [D.top z hd,D.top (z+1) (by rwa [norm_project_unit]),
    D.bot (conj z) (by rw [← norm_project_conj,starRingEnd_self_apply]; exact hd),mirror_conj]
  exact ⟨(hu _ ((project_lt_iff hh).mp hr).le).2.2.2,rfl⟩

theorem radius_tendsto (hh : 0 < h) : Tendsto (radius h) atTop (𝓝 0) := by
  have hd : Tendsto (fun y : ℝ => y/h) atTop atTop := by
    simpa only [div_eq_mul_inv,id_eq] using
      (tendsto_id.atTop_mul_const (inv_pos.mpr hh))
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (hd.const_mul_atTop Real.two_pi_pos))

theorem agrees_above (hh : 0 < h) (D : Sealed h M U (mirror U)) :
    ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → D.F.E z = U z := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((radius_tendsto hh).eventually_lt_const D.pos)
  refine ⟨Y,fun z hz => D.top z ?_⟩
  rw [norm_project]
  exact hY _ hz

/-- The fields of a normalized cylinder, followed by exact agreement
with the given upper solution.  The atlas radii are the two used in
`Sealed.atlas`. -/
theorem normalized_fields (hh : 0 < h) (hm : Differentiable ℂ M)
    (hp : ∀ z, M (z+1) = M z)
    (hr : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z)
    (hu : Upper h R M U) :
    ∃ D : Sealed h M U (mirror U),
      h ≠ 0 ∧ Differentiable ℂ M ∧ (∀ z, M (z+1) = M z) ∧
      (∀ z, (M (conj z)).map (starRingEnd ℂ) = M z) ∧
      0 < D.δ/2 ∧ 0 < 2*D.δ⁻¹ ∧ D.F.EndHolomorphic (D.δ/2) (2*D.δ⁻¹) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖project h z‖ < δ →
        D.F.E (z+1) = D.F.E z * !![-project h z,0;0,-1/project h z] ∧
        D.F.E (conj z) = (D.F.E z).map (starRingEnd ℂ)) ∧
      ∃ Y : ℝ, ∀ z : ℂ, Y ≤ z.im → D.F.E z = U z := by
  obtain ⟨hU,hV⟩ := both_ends hh hr hu
  obtain ⟨D⟩ := sealed_exists hh hm (radius_pos h R) (radius_pos h R) hU hV
  exact ⟨D,hh.ne',hm,hp,hr,half_pos D.pos,mul_pos two_pos (inv_pos.mpr D.pos),
    D.ends,top_identities hh hu D,agrees_above hh D⟩

end CriticalAMO.SmoothCylinder.Reflected
