module

public import AA_SmoothCylinder
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Thickening

/-! # Removing the winding obstruction to smooth SL₂ gluing -/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Tangent Matrix Set Filter Topology Metric
open scoped ContDiff Matrix.Norms.Elementwise

variable {G : ℂ → Mat} {r : ℝ}

private theorem circle_dim (r : ℝ) : dimH (sphere (0:ℂ) r) ≤ 1 := by
  let f := fun x : ℝ => (r:ℂ) * Complex.exp (x * Complex.I)
  have hf : Differentiable ℝ f := by unfold f; fun_prop
  have h : sphere (0:ℂ) r ⊆ range f := by
    intro z hz
    have hn : ‖z‖ = r := by simpa [mem_sphere] using hz
    exact ⟨z.arg,by unfold f; rw [← hn]; exact Complex.norm_mul_exp_arg_mul_I z⟩
  exact (dimH_mono h).trans (by simpa using hf.dimH_range_le)

/-- On the entire gluing circle, one *constant* row operation suffices. -/
theorem circle_shear (hg : ∀ z : ℂ, ‖z‖ = r → ContDiffAt ℝ ∞ G z)
    (hd : ∀ z : ℂ, ‖z‖ = r → (G z).det = 1) :
    ∃ c : ℂ, ∀ z : ℂ, ‖z‖ = r → (lower c * G z) 1 0 ≠ 0 := by
  let S := {z : ℂ | ‖z‖ = r ∧ G z 0 0 ≠ 0}
  let f := fun z : ℂ => -(G z 1 0) / G z 0 0
  have hf : DifferentiableOn ℝ f S := by
    intro z hz
    have h := smoothAt_iff.mp (hg z hz.1)
    unfold f
    simp only [div_eq_mul_inv]
    exact (((h 1 0).neg.differentiableAt (by simp)).mul
      ((h 0 0).differentiableAt (by simp) |>.inv hz.2)).differentiableWithinAt
  have hsub : S ⊆ sphere (0:ℂ) r := by
    intro z hz
    simpa [mem_sphere] using hz.1
  have hex : ∃ c, c ∉ f '' S := by
    by_contra! hall
    have he : f '' S = univ := eq_univ_of_forall hall
    have h := hf.dimH_image_le.trans ((dimH_mono hsub).trans (circle_dim r))
    rw [he,Real.dimH_univ_eq_finrank,Complex.finrank_real_complex] at h
    norm_num at h
  obtain ⟨c,hc⟩ := hex
  refine ⟨c,fun z hz he => ?_⟩
  simp [lower,Matrix.mul_apply,Fin.sum_univ_two] at he
  by_cases ha : G z 0 0 = 0
  · have hb : G z 1 0 = 0 := by simpa [ha] using he
    have hh := hd z hz
    simp [det_fin_two,ha,hb] at hh
  exact hc ⟨z,⟨hz,ha⟩,(div_eq_iff ha).mpr (by linear_combination -he)⟩

theorem band_shear (hr : 0 < r)
    (hg : ∀ z : ℂ, ‖z‖ = r → ContDiffAt ℝ ∞ G z)
    (hd : ∀ z : ℂ, ‖z‖ = r → (G z).det = 1) :
    ∃ c : ℂ, ∃ δ > 0, ∀ z : ℂ, |‖z‖-r| < δ → (lower c * G z) 1 0 ≠ 0 := by
  obtain ⟨c,hc⟩ := circle_shear hg hd
  let V := {z | (lower c * G z) 1 0 ≠ 0}
  have h : sphere (0:ℂ) r ⊆ interior V := by
    intro z hz
    have hn : ‖z‖ = r := by simpa [mem_sphere] using hz
    have ht : ContinuousAt (fun w => (lower c * G w) 1 0) z :=
      (smoothAt_iff.mp (smoothAt_mul contDiffAt_const (hg z hn)) 1 0).continuousAt
    exact mem_interior_iff_mem_nhds.mpr (ht.eventually_ne (hc z hn))
  obtain ⟨δ,hδ,hs⟩ := (isCompact_sphere (0:ℂ) r).exists_thickening_subset_open
    isOpen_interior h
  refine ⟨c,δ,hδ,fun z hz => interior_subset (hs (mem_thickening_iff.mpr ?_))⟩
  refine ⟨(r:ℂ) * Complex.exp (z.arg * Complex.I),?_,?_⟩
  · simp [Complex.norm_exp_ofReal_mul_I,abs_of_pos hr]
  rw [dist_eq_norm]
  conv_lhs =>
    arg 1
    lhs
    rw [← Complex.norm_mul_exp_arg_mul_I z]
  rw [← sub_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]
  exact hz

/-- Interpolate simultaneously in four elementary factors. No logarithm
of a non-vanishing loop is involved. -/
def blend (c t : ℂ) (A : Mat) : Mat :=
  let B := lower c * A
  lower (t * -c) * (upper (t * ((B 0 0 - 1) / B 1 0)) *
    lower (t * B 1 0) * upper (t * ((B 1 1 - 1) / B 1 0)))

@[simp] theorem blend_det (c t : ℂ) (A : Mat) : (blend c t A).det = 1 := by
  simp [blend,det_mul]

@[simp] theorem blend_zero (c : ℂ) (A : Mat) : blend c 0 A = 1 := by
  simp [blend]

theorem blend_one {c : ℂ} {A : Mat} (hd : A.det = 1) (hc : (lower c * A) 1 0 ≠ 0) :
    blend c 1 A = A := by
  have hh : lower (-c) * lower c = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [blend,one_mul]
  rw [factor_three _ (by rw [det_mul,det_lower,hd,one_mul]) hc,← mul_assoc,hh,one_mul]

theorem blend_smooth {c z : ℂ} {t : ℂ → ℂ} (ht : ContDiffAt ℝ ∞ t z)
    (hg : ContDiffAt ℝ ∞ G z) (hc : (lower c * G z) 1 0 ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => blend c (t w) (G w)) z := by
  have hb := smoothAt_iff.mp (smoothAt_mul (contDiffAt_const (c := lower c)) hg)
  have hi := (hb 1 0).inv hc
  simp only [blend,div_eq_mul_inv]
  exact smoothAt_mul (smooth_lower.contDiffAt.comp z (ht.mul contDiffAt_const))
    (smoothAt_mul (smoothAt_mul
      (smooth_upper.contDiffAt.comp z (ht.mul (((hb 0 0).sub contDiffAt_const).mul hi)))
      (smooth_lower.contDiffAt.comp z (ht.mul (hb 1 0))))
      (smooth_upper.contDiffAt.comp z (ht.mul (((hb 1 1).sub contDiffAt_const).mul hi))))

def weight (a b : ℝ) (z : ℂ) : ℂ :=
  (Real.smoothTransition ((b^2 - ‖z‖^2)/(b^2-a^2)) : ℝ)

theorem weight_smooth (a b : ℝ) : ContDiff ℝ ∞ (weight a b) := by
  have hs : ContDiff ℝ ∞ (fun z : ℂ => ‖z‖^2) := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    exact (hr.mul hr).add (hi.mul hi)
  exact Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub hs).div_const _))

theorem weight_one {a b : ℝ} {z : ℂ} (hab : a < b) (hz : ‖z‖ ≤ a) :
    weight a b z = 1 := by
  have hp := norm_nonneg z
  have ha := hp.trans hz
  rw [weight,Real.smoothTransition.one_of_one_le ((one_le_div (by nlinarith)).mpr
    (by nlinarith)),Complex.ofReal_one]

theorem weight_zero {a b : ℝ} {z : ℂ} (ha : 0 < a) (hab : a < b) (hz : b ≤ ‖z‖) :
    weight a b z = 0 := by
  rw [weight,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by nlinarith)),Complex.ofReal_zero]

/-- Interpolate only in a thin annulus where *all four factors* are
smooth. Neither a logarithm nor an angular coordinate is required. -/
theorem close_seam (R : ℝ) (hr : 0 < R)
    (hg : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → ContDiffAt ℝ ∞ G z)
    (hd : ∀ z : ℂ, z ≠ 0 → ‖z‖ < R → (G z).det = 1) :
    ∃ L : ℂ → Mat, (∀ z : ℂ, z ≠ 0 → ContDiffAt ℝ ∞ L z) ∧
      (∀ z : ℂ, z ≠ 0 → (L z).det = 1) ∧
      (∀ z : ℂ, z ≠ 0 → ‖z‖ < R/4 → L z = G z) ∧
      (∀ z : ℂ, R ≤ ‖z‖ → L z = 1) := by
  let a := R/2
  have ha : 0 < a := half_pos hr
  have har : a < R := half_lt_self hr
  obtain ⟨c,δ,hδ,hc⟩ := band_shear (G := G) ha
    (fun z hz => hg z (norm_pos_iff.mp (hz.symm ▸ ha)) (hz.trans_lt har))
    (fun z hz => hd z (norm_pos_iff.mp (hz.symm ▸ ha)) (hz.trans_lt har))
  obtain ⟨b,hab,hb⟩ := exists_between (lt_min har (lt_add_of_pos_right a hδ))
  obtain ⟨hbr,hbδ⟩ := lt_min_iff.mp hb
  let F (z : ℂ) := blend c (weight a b z) (G z)
  let L (z : ℂ) := if ‖z‖ < a then G z else F z
  have hout (z : ℂ) (hz : b ≤ ‖z‖) : L z = 1 := by
    rw [show L z = F z from ite_eq_right (not_lt.mpr (hab.le.trans hz))]
    simp only [F,weight_zero ha hab hz,blend_zero]
  refine ⟨L,?_,?_,fun z _ hz => ite_eq_left (show ‖z‖ < a by unfold a; linarith),
    fun z hz => hout z (hbr.le.trans hz)⟩
  · intro z hz
    by_cases hin : ‖z‖ < a
    · apply (hg z hz (hin.trans har)).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hin] with w hw
      exact ite_eq_left hw
    by_cases hlarge : b < ‖z‖
    · apply (contDiffAt_const (c := (1 : Mat))).congr_of_eventuallyEq
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hlarge]
        with w hw using hout w hw.le
    have hnear : |‖z‖-a| < δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hin))]
      linarith
    have hs := blend_smooth (weight_smooth a b).contDiffAt
      (hg z hz (lt_of_le_of_lt (le_of_not_gt hlarge) hbr)) (hc z hnear)
    apply hs.congr_of_eventuallyEq
    have ht : Continuous (fun w : ℂ => |‖w‖-a|) := by fun_prop
    filter_upwards [ht.continuousAt.eventually_lt_const hnear,
      continuousAt_id.eventually_ne hz] with w hw hwn
    by_cases hwa : ‖w‖ < a
    · rw [show L w = G w from ite_eq_left hwa,weight_one hab hwa.le,
        blend_one (hd w hwn (hwa.trans har)) (hc _ hw)]
    exact ite_eq_right hwa
  · intro z hz
    unfold L
    split
    · exact hd _ hz (by exact lt_trans (by assumption) har)
    exact blend_det _ _ _

end CriticalAMO.SmoothCylinder
