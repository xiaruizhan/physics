module

public import AA_FrameAnti
public import AA_CappedAtlas
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Descending translation and real structure from the logarithmic cover -/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder.Frame
open Filter Matrix FrameSection
open Tangent (Mat)
open FrameWronskian (reflect reflect_ne)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h r R : ℝ} {M : ℂ → Mat}

/-- Data on the cover in a constant real basis. The end identities are
required only at the upper end; the second one determines the lower end. -/
structure Normalized (F : Frame h M) (r R : ℝ) : Prop where
  freq : h ≠ 0
  entire : Differentiable ℂ M
  period : ∀ z, M (z+1) = M z
  real : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z
  inner : 0 < r
  outer : 0 < R
  ends : F.EndHolomorphic r R
  top : ∃ δ : ℝ, 0 < δ ∧ ∀ z, ‖project h z‖ < δ →
    F.E (z+1) = F.E z * !![-project h z,0;0,-1/project h z] ∧
    F.E (conj z) = (F.E z).map (starRingEnd ℂ)

theorem project_add_one (h : ℝ) (z : ℂ) :
    project h (z+1) = project h 1 * project h z := by
  rw [project_exp, project_exp, project_exp, ← Complex.exp_add]
  congr 1
  ring

theorem project_conj (h : ℝ) (z : ℂ) :
    project h (conj z) = reflect (project h z) := by
  rw [reflect, project_exp, project_exp, ← Complex.exp_conj, ← Complex.exp_neg]
  norm_num [neg_div]
  rw [show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two, map_add, map_one]]

theorem norm_project_one (h : ℝ) : ‖project h 1‖ = 1 := by
  rw [project, GaussianEnd.norm_phase]
  simp

private theorem conjugate_mulVec (P : Mat) (x : Vec) :
    P.map (starRingEnd ℂ) *ᵥ star x = star (P *ᵥ x) := by
  ext i
  simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private theorem conjugate_twice (P : Mat) :
    (P.map (starRingEnd ℂ)).map (starRingEnd ℂ) = P := by
  ext i j
  simp

variable (F : Frame h M)

def L (t : ℂ) : Mat :=
  (F.E (sheet h t t))⁻¹ * F.E (sheet h t t + 1)

def K (t : ℂ) : Mat :=
  (F.E (sheet h t t))⁻¹ * (F.E (conj (sheet h t t))).map (starRingEnd ℂ)

def J (t : ℂ) (x : Vec) : Vec := F.K t *ᵥ star x

private theorem relative_descends {G : ℂ → Mat} (hh : h ≠ 0)
    (hG : ∀ z, G (z+h) = M z * G z) (z : ℂ) :
    let t := project h z
    (F.E (sheet h t t))⁻¹ * G (sheet h t t) = (F.E z)⁻¹ * G z := by
  have hp : Function.Periodic (fun w => (F.E w)⁻¹ * G w) (h : ℂ) := by
    intro w
    dsimp only
    have he : G (w+h) = F.E (w+h) * ((F.E w)⁻¹ * G w) := by
      rw [hG,F.shift,mul_assoc,← mul_assoc (F.E w),
        mul_nonsing_inv _ (by simp [F.unimodular]),one_mul]
    rw [he, ← mul_assoc, nonsing_inv_mul _ (by simp [F.unimodular]), one_mul]
  obtain ⟨n,hn⟩ := (project_eq_iff hh _ z).mp
    (project_sheet hh (project_ne _ _) (project_ne _ _))
  dsimp only
  rw [hn]
  exact hp.int_mul n z

theorem L_det (t : ℂ) : (F.L t).det = 1 := by
  simp [L, det_mul, F.unimodular]

theorem K_det (t : ℂ) : (F.K t).det = 1 := by
  have h (P : Mat) : (P.map (starRingEnd ℂ)).det = conj P.det := by
    simp [det_fin_two]
  simp [K, det_mul, h, F.unimodular]

theorem J_anti (t c : ℂ) (x : Vec) :
    F.J t (c • x) = conj c • F.J t x := by
  rw [J, star_smul, mulVec_smul, J]
  rfl

theorem J_volume (t : ℂ) (x y : Vec) :
    ‖FrameSection.wedge (F.J t x) (F.J t y)‖ = ‖FrameSection.wedge x y‖ := by
  have hw : FrameSection.wedge (star x) (star y) = conj (FrameSection.wedge x y) := by
    simp [FrameSection.wedge]
  rw [J,J,wedge_mul,F.K_det,one_mul,hw,Complex.norm_conj]

namespace Normalized
variable {F} (N : F.Normalized r R)
include N

theorem L_project (z : ℂ) :
    F.L (project h z) = (F.E z)⁻¹ * F.E (z+1) :=
  F.relative_descends (G := fun w => F.E (w+1)) N.freq
    (fun w => by rw [add_right_comm, F.shift, N.period]) z

theorem K_project (z : ℂ) :
    F.K (project h z) = (F.E z)⁻¹ * (F.E (conj z)).map (starRingEnd ℂ) :=
  F.relative_descends (G := fun w => (F.E (conj w)).map (starRingEnd ℂ)) N.freq
    (fun w => by rw [map_add, Complex.conj_ofReal, F.shift, Matrix.map_mul, N.real]) z

theorem J_project (z : ℂ) (x : Vec) :
    F.J (project h z) x = (F.E z)⁻¹ *ᵥ star (F.E (conj z) *ᵥ x) := by
  rw [J, N.K_project, ← mulVec_mulVec, conjugate_mulVec]

theorem E_L (z : ℂ) : F.E z * F.L (project h z) = F.E (z+1) := by
  rw [N.L_project, ← mul_assoc, mul_nonsing_inv _ (by simp [F.unimodular]), one_mul]

theorem E_J (z : ℂ) (x : Vec) :
    F.E z *ᵥ F.J (project h z) x = star (F.E (conj z) *ᵥ x) := by
  rw [N.J_project, mulVec_mulVec, mul_nonsing_inv _ (by simp [F.unimodular]), one_mulVec]

theorem invol (t : ℂ) (ht : t ≠ 0) (x : Vec) :
    F.J t (F.J (reflect t) x) = x := by
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_, project_sheet N.freq ht ht⟩
  apply mulVec_injective_of_det_ne_zero ((F.unimodular z).trans_ne one_ne_zero)
  rw [← project_conj, N.E_J, N.E_J, star_star, starRingEnd_self_apply]

theorem commute (t : ℂ) (ht : t ≠ 0) (x : Vec) :
    F.J t (F.L (reflect t) *ᵥ x) = F.L t *ᵥ F.J (project h 1 * t) x := by
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_, project_sheet N.freq ht ht⟩
  apply mulVec_injective_of_det_ne_zero ((F.unimodular z).trans_ne one_ne_zero)
  rw [← project_conj, ← project_add_one, N.E_J, mulVec_mulVec, N.E_L,
    mulVec_mulVec, N.E_L, N.E_J, map_add, map_one]

theorem zero_chart (w : ℂ) : (F.capped r R).B 0 w = 1 := by
  change F.cappedChart r R 0 w = 1
  rw [F.cap_eq (show inCap r R 0 from Or.inl (by simpa using N.inner.le))]

theorem near_zero :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      F.L t = !![-t,0;0,-1/t] ∧ ∀ x, F.J t x = star x := by
  obtain ⟨δ,hδ,htop⟩ := N.top
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) hδ),
    self_mem_nhdsWithin] with t ht hn
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_, project_sheet N.freq hn hn⟩
  obtain ⟨hL,hK⟩ := htop z (by simpa [Metric.mem_ball] using ht)
  constructor
  · rw [N.L_project,hL,← mul_assoc,nonsing_inv_mul _ (by simp [F.unimodular]),one_mul]
  · intro x
    rw [J,N.K_project,hK,conjugate_twice,nonsing_inv_mul _ (by simp [F.unimodular]),one_mulVec]

theorem near_infty :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ x, F.J t⁻¹ x = star x := by
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      simpa using hz
  filter_upwards [hc.eventually N.near_zero, self_mem_nhdsWithin] with t ht hn x
  have h' := N.invol t⁻¹ (inv_ne_zero hn) (star x)
  rw [show reflect t⁻¹ = conj t by simp [reflect], ht.2, star_star] at h'
  exact h'

/-- Any analytic lift of a varying nonzero base coordinate differs
from the prescribed local frame by a holomorphic SL₂ matrix. -/
theorem compare {a : ℂ} {g s : ℂ → ℂ}
    (hg : AnalyticAt ℂ g a) (hs : AnalyticAt ℂ s a)
    (he : ∀ᶠ w in 𝓝 a, project h (s w) = g w) :
    ∃ Q : ℂ → Mat, AnalyticAt ℂ Q a ∧ (∀ w, (Q w).det = 1) ∧
      ∀ᶠ w in 𝓝 a, F.E (s w) = Q w * (F.capped r R).B (g a) (g w) := by
  have hne : g a ≠ 0 := he.self_of_nhds.symm.trans_ne (project_ne _ _)
  by_cases hc : inCap r R (g a)
  · have hf : AnalyticAt ℂ F.E (s a) := N.ends _ (by
      rw [he.self_of_nhds]
      exact (hc.eventually_collar N.inner N.outer).self_of_nhds)
    refine ⟨fun w => F.E (s w), hf.fun_comp hs, fun w => F.unimodular _, ?_⟩
    apply Eventually.of_forall
    intro w
    change F.E (s w) = F.E (s w) * F.cappedChart r R (g a) (g w)
    rw [F.cap_eq hc, mul_one]
  · have hq := (sheet_analytic h hne).fun_comp hg
    obtain ⟨n,hn⟩ := project_germ N.freq hs.continuousAt hq.continuousAt (by
      filter_upwards [he,hg.continuousAt.eventually_ne hne] with w hw hw₀
      rw [hw,project_sheet N.freq hne hw₀])
    obtain ⟨P,hP,hd,hΔ⟩ := F.deck N.entire n
    refine ⟨fun w => P (sheet h (g a) (g w)), (hP.analyticAt _).fun_comp hq,
      fun _ => hd _, ?_⟩
    filter_upwards [hn] with w hw
    change F.E (s w) = P _ * F.cappedChart r R (g a) (g w)
    rw [hw,hΔ,F.annulus_eq hc]
    rfl

theorem compare_sheet {a : ℂ} (ha : a ≠ 0) :
    ∃ Q : ℂ → Mat, AnalyticAt ℂ Q a ∧ (∀ w, (Q w).det = 1) ∧
      ∀ᶠ w in 𝓝 a, F.E (sheet h a w) = Q w * (F.capped r R).B a w := by
  apply N.compare (g := id) analyticAt_id (sheet_analytic h ha)
  filter_upwards [continuousAt_id.eventually_ne ha] with w hw
  exact project_sheet N.freq ha hw

omit N in
private theorem entries {a : ℂ} {P : ℂ → Mat} (hp : AnalyticAt ℂ P a) :
    MatrixGerm P a := by
  intro i j
  exact (analyticAt_pi_iff (f := fun j z => P z i j)).mp
    ((analyticAt_pi_iff (f := fun i z => P z i)).mp hp i) j

omit N in
private theorem product {a : ℂ} {P Q : ℂ → Mat}
    (hp : MatrixGerm P a) (hq : MatrixGerm Q a) :
    MatrixGerm (fun w => P w * Q w) a := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hp i 0).mul (hq 0 j)).add ((hp i 1).mul (hq 1 j))

theorem L_change (a : ℂ) (ha : a ≠ 0) :
    ∃ H, MatrixGerm H a ∧ ∀ᶠ w in 𝓝 a, ∀ x,
      (F.capped r R).B a w *ᵥ (F.L w *ᵥ x) =
        H w *ᵥ ((F.capped r R).B (project h 1 * a) (project h 1 * w) *ᵥ x) := by
  obtain ⟨Q,hq,hd,hQ⟩ := N.compare_sheet ha
  have hg : AnalyticAt ℂ (fun w => project h 1*w) a := by fun_prop
  have hs : AnalyticAt ℂ (fun w => sheet h a w + 1) a :=
    (sheet_analytic h ha).add analyticAt_const
  obtain ⟨P,hp,-,hP⟩ := N.compare hg hs (by
    filter_upwards [continuousAt_id.eventually_ne ha] with w hw
    rw [project_add_one,project_sheet N.freq ha (show w ≠ 0 from hw)])
  refine ⟨fun w => (Q w)⁻¹ * P w, product (entries (analytic_inv hq hd)) (entries hp), ?_⟩
  filter_upwards [hQ,hP,continuousAt_id.eventually_ne ha] with w h₁ h₂ hw x
  have he := N.E_L (sheet h a w)
  rw [project_sheet N.freq ha (show w ≠ 0 from hw),h₁,h₂,mul_assoc] at he
  apply mulVec_injective_of_det_ne_zero ((hd w).trans_ne one_ne_zero)
  rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, ← mul_assoc (Q w) (Q w)⁻¹,
    mul_nonsing_inv _ (by simp [hd]),one_mul,mulVec_mulVec,mul_assoc,he]

omit N in
private theorem mirror {a : ℂ} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (conj a)) :
    AnalyticAt ℂ (fun w => conj (f (conj w))) a := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(Complex.continuous_conj.tendsto a).eventually hf.eventually_analyticAt]
    with w hw
  exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt

theorem J_change (a : ℂ) (ha : a ≠ 0) :
    ∃ H, MatrixGerm H a ∧ ∀ᶠ w in 𝓝 a, ∀ x,
      (F.capped r R).B a w *ᵥ F.J w x =
        H w *ᵥ star ((F.capped r R).B (reflect a) (reflect w) *ᵥ x) := by
  obtain ⟨Q,hq,hd,hQ⟩ := N.compare_sheet ha
  have hca : conj a ≠ 0 := by simpa
  have hg : AnalyticAt ℂ (fun w : ℂ => w⁻¹) (conj a) := analyticAt_id.inv hca
  have hs : AnalyticAt ℂ (fun w => conj (sheet h a (conj w))) (conj a) :=
    mirror (by simpa using sheet_analytic h ha)
  obtain ⟨P,hp,-,hP⟩ := N.compare hg hs (by
    filter_upwards [continuousAt_id.eventually_ne hca] with w hw
    have hw' : conj w ≠ 0 := by simpa using (show w ≠ 0 from hw)
    rw [project_conj,project_sheet N.freq ha hw']
    simp [reflect])
  have hP' : MatrixGerm (fun w => (P (conj w)).map (starRingEnd ℂ)) a :=
    fun i j => mirror (entries hp i j)
  refine ⟨fun w => (Q w)⁻¹ * (P (conj w)).map (starRingEnd ℂ),
    product (entries (analytic_inv hq hd)) hP', ?_⟩
  filter_upwards [hQ,(Complex.continuous_conj.tendsto a).eventually hP,
    continuousAt_id.eventually_ne ha] with w h₁ h₂ hw x
  simp only [starRingEnd_self_apply] at h₂
  have he := N.E_J (sheet h a w) x
  rw [project_sheet N.freq ha (show w ≠ 0 from hw),h₁,h₂,← mulVec_mulVec,
    ← mulVec_mulVec, ← conjugate_mulVec] at he
  apply mulVec_injective_of_det_ne_zero ((hd w).trans_ne one_ne_zero)
  rw [he, mulVec_mulVec, ← mul_assoc (Q w) (Q w)⁻¹,
    mul_nonsing_inv _ (by simp [hd]),one_mul]
  rfl

/-- The standard conjugation on the logarithmic cover descends, even
when the chosen smooth frame is not real on the middle cylinder. -/
def reality : Reality (F.capped r R) where
  J := F.J
  anti t _ := F.J_anti t
  invol := N.invol
  local_change := N.J_change
  to_zero := by
    refine ⟨fun _ => 1, fun _ _ => analyticAt_const, ?_⟩
    filter_upwards [N.near_zero] with w hw x
    rw [N.zero_chart, hw.2]
  to_infty := by
    refine ⟨fun _ => 1, fun _ _ => analyticAt_const, by simp, ?_⟩
    filter_upwards [N.near_infty] with w hw x
    rw [N.zero_chart, hw, one_mulVec, one_mulVec]

/-- The base rotation and upper multiplier are taken from the same
projective coordinate as the capped atlas. -/
def translation : Translation N.reality (project h 1) where
  L := F.L
  rotation := norm_project_one h
  det t _ := F.L_det t
  local_change := N.L_change
  top := by
    filter_upwards [N.near_zero] with w hw x
    rw [N.zero_chart, N.zero_chart, one_mulVec, one_mulVec, hw.1]
  commute := N.commute
  real_volume t _ := F.J_volume t

theorem translation_project (z : ℂ) :
    N.translation.L (project h z) = (F.E z)⁻¹ * F.E (z+1) :=
  N.L_project z

theorem reality_project (z : ℂ) (x : Vec) :
    N.reality.J (project h z) x = (F.E z)⁻¹ *ᵥ star (F.E (conj z) *ᵥ x) :=
  N.J_project z x

theorem alternative {H : ℂ} (hH : H^2 = project h 1) :
    CriticalAMO.Frame.Framed (F.capped r R) ∨
      ∃ u E D, N.translation.AntiFramed H u E D :=
  N.translation.smooth_alternative
    (F.capped_smooth N.freq N.entire N.inner N.outer N.ends) hH

end Normalized

end CriticalAMO.SmoothCylinder.Frame
