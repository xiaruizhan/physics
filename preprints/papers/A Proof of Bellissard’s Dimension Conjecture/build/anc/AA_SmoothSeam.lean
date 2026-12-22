module

public import AA_SmoothCylinder

/-! # Descending the end gauge to a punctured disk (Frame §1)

The common transfer matrix cancels from the change of frame.  Although
the principal logarithm does not supply a smooth section everywhere,
the descended gauge agrees locally with any analytic logarithmic branch.
The two ends use mutually inverse coordinates and the same argument.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Matrix Filter Set
open Tangent (Mat)
open scoped Topology ContDiff Matrix.Norms.Elementwise

inductive Pole
  | zero
  | infinity

variable {h R : ℝ} {M U : ℂ → Mat} {a w z : ℂ} {p : Pole}

namespace Pole

def coord : Pole → ℂ → ℂ
  | .zero => id
  | .infinity => Inv.inv

@[simp] theorem coord_coord (p : Pole) (w : ℂ) : p.coord (p.coord w) = w := by
  cases p <;> simp [coord]

theorem coord_ne (p : Pole) (hw : w ≠ 0) : p.coord w ≠ 0 := by
  cases p <;> simp [coord,hw]

theorem coord_analytic (p : Pole) (ha : a ≠ 0) : AnalyticAt ℂ p.coord a := by
  cases p with
  | zero => exact analyticAt_id
  | infinity => exact analyticAt_id.inv ha

def phase (p : Pole) (h : ℝ) (z : ℂ) : ℂ := p.coord (project h z)

@[simp] theorem phase_zero (h : ℝ) (z : ℂ) : zero.phase h z = project h z := rfl

@[simp] theorem phase_infinity (h : ℝ) (z : ℂ) :
    infinity.phase h z = (project h z)⁻¹ := rfl

theorem phase_ne (p : Pole) (h : ℝ) (z : ℂ) : p.phase h z ≠ 0 :=
  p.coord_ne (project_ne h z)

theorem phase_analytic (p : Pole) (h : ℝ) (z : ℂ) : AnalyticAt ℂ (p.phase h) z :=
  (p.coord_analytic (project_ne h z)).fun_comp (f := project h) (project_analytic h z)

theorem phase_shift (p : Pole) (hh : h ≠ 0) (z : ℂ) :
    p.phase h (z+h) = p.phase h z := by
  rw [phase,project_shift hh,phase]

theorem phase_fiber (hh : h ≠ 0) (he : p.phase h z = p.phase h w) :
    ∃ n : ℤ, z = w + n * (h : ℂ) := by
  apply (project_eq_iff hh z w).mp
  simpa only [phase,coord_coord] using congrArg p.coord he

def branch (p : Pole) (h : ℝ) (a w : ℂ) : ℂ := sheet h (p.coord a) (p.coord w)

theorem phase_branch (p : Pole) (hh : h ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) :
    p.phase h (p.branch h a w) = w := by
  rw [phase,branch,project_sheet hh (p.coord_ne ha) (p.coord_ne hw),coord_coord]

theorem branch_analytic (p : Pole) (h : ℝ) (ha : a ≠ 0) :
    AnalyticAt ℂ (p.branch h a) a :=
  (sheet_analytic h (p.coord_ne ha)).fun_comp (p.coord_analytic ha)

end Pole

/-- The same shift as the cylinder frame, imposed only on the end. -/
structure EndFrame (p : Pole) (h R : ℝ) (M U : ℂ → Mat) : Prop where
  analytic : ∀ z, ‖p.phase h z‖ < R → AnalyticAt ℂ U z
  det : ∀ z, ‖p.phase h z‖ < R → (U z).det = 1
  shift : ∀ z, ‖p.phase h z‖ < R → U (z+h) = M z * U z

namespace Frame
variable (F : Frame h M)

def relative (U : ℂ → Mat) (z : ℂ) := (F.E z)⁻¹ * U z

theorem mul_relative (U : ℂ → Mat) (z : ℂ) : F.E z * F.relative U z = U z := by
  rw [relative,← mul_assoc,mul_nonsing_inv _ (show IsUnit (F.E z).det by
    simp [F.unimodular]),one_mul]

theorem relative_shift (hU : EndFrame p h R M U) (hz : ‖p.phase h z‖ < R) :
    F.relative U (z+h) = F.relative U z := by
  have he : F.E (z+h) * F.relative U z = U (z+h) := by
    rw [hU.shift z hz,F.shift,mul_assoc,F.mul_relative]
  rw [relative,← he,← mul_assoc,
    nonsing_inv_mul _ (show IsUnit (F.E (z+h)).det by simp [F.unimodular]),one_mul]

theorem relative_fiber (hh : h ≠ 0) (hU : EndFrame p h R M U)
    (hz : ‖p.phase h z‖ < R) (he : p.phase h z = p.phase h w) :
    F.relative U z = F.relative U w := by
  let G (y : ℂ) := if ‖p.phase h y‖ < R then F.relative U y else 1
  have hp : Function.Periodic G (h : ℂ) := by
    intro y
    unfold G
    rw [p.phase_shift hh]
    by_cases hy : ‖p.phase h y‖ < R
    · simp only [ite_eq_left hy,F.relative_shift hU hy]
    · simp only [ite_eq_right hy]
  obtain ⟨n,hn⟩ := Pole.phase_fiber hh he
  have hzw : G z = G w := by rw [hn,hp.int_mul n]
  have hw : ‖p.phase h w‖ < R := he ▸ hz
  simpa only [G,ite_eq_left hz,ite_eq_left hw] using hzw

theorem relative_smooth (hU : EndFrame p h R M U) (hz : ‖p.phase h z‖ < R) :
    ContDiffAt ℝ ∞ (F.relative U) z :=
  smoothAt_mul (smooth_inv F.smooth F.unimodular).contDiffAt
    ((hU.analytic z hz).contDiffAt.restrict_scalars ℝ)

/-- The diagonal choice of a sheet is only set-theoretic; for smoothness
we will replace it locally by a sheet with fixed center. -/
def seam (p : Pole) (U : ℂ → Mat) (a : ℂ) : Mat :=
  F.relative U (p.branch h a a)

theorem seam_phase (hh : h ≠ 0) (hU : EndFrame p h R M U)
    (hz : ‖p.phase h z‖ < R) :
    F.seam p U (p.phase h z) = F.relative U z :=
  (F.relative_fiber hh hU hz
    (p.phase_branch hh (p.phase_ne h z) (p.phase_ne h z)).symm).symm

theorem seam_mul (hh : h ≠ 0) (hU : EndFrame p h R M U)
    (hz : ‖p.phase h z‖ < R) :
    F.E z * F.seam p U (p.phase h z) = U z := by
  rw [F.seam_phase hh hU hz,F.mul_relative]

theorem seam_det (hh : h ≠ 0) (hU : EndFrame p h R M U) (ha : a ≠ 0)
    (haR : ‖a‖ < R) : (F.seam p U a).det = 1 := by
  have hz : ‖p.phase h (p.branch h a a)‖ < R := by rwa [p.phase_branch hh ha ha]
  simp [seam,relative,det_mul,det_nonsing_inv,F.unimodular,hU.det _ hz]

theorem seam_smooth (hh : h ≠ 0) (hU : EndFrame p h R M U) (ha : a ≠ 0)
    (haR : ‖a‖ < R) : ContDiffAt ℝ ∞ (F.seam p U) a := by
  have hz : ‖p.phase h (p.branch h a a)‖ < R := by rwa [p.phase_branch hh ha ha]
  have hg := (p.branch_analytic h ha).contDiffAt (n := ∞) |>.restrict_scalars ℝ
  refine ((F.relative_smooth hU hz).comp a (f := p.branch h a) hg).congr_of_eventuallyEq ?_
  have hn : ContinuousAt (fun w : ℂ => ‖w‖) a := continuous_norm.continuousAt
  filter_upwards [continuousAt_id.eventually_ne ha,hn.eventually_lt continuousAt_const haR]
    with w hw hwR
  change w ≠ 0 at hw
  have he := p.phase_branch hh ha hw
  have hx := F.seam_phase hh hU (z := p.branch h a w) (by rwa [he])
  rwa [he] at hx

theorem seam_smoothOn (hh : h ≠ 0) (hU : EndFrame p h R M U) :
    ContDiffOn ℝ ∞ (F.seam p U) {a | 0 < ‖a‖ ∧ ‖a‖ < R} :=
  fun _ ha => (F.seam_smooth hh hU (norm_pos_iff.mp ha.1) ha.2).contDiffWithinAt

end Frame

end CriticalAMO.SmoothCylinder
