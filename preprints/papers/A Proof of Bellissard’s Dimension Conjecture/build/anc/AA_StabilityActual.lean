module

public import AA_StabilityCollar

/-! # Ordinary and vanishing-section solutions in the same two collars -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Set Filter RealUpper SmoothCylinder Monodromy
open FrameSection (Vec)
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise Real

variable {p : Point} {h Y : ℝ} {F : Germ} {W : Family} {u : ℂ → Vec}
  {c : Build h p}

theorem origin (hw : c.IsOrdinary W) : c.D.F.lift W 0 = 1 := by
  simpa [SmoothCylinder.Frame.lift,project,GaussianEnd.phase] using hw.base

theorem normFrame_eq (hw : c.IsOrdinary W) :
    Orientation.normFrame c W = c.D.F.lift W := by
  funext z
  simp [Orientation.normFrame,origin hw]

theorem Valid.ordinary (a : Valid h Y F p) (hh : 0 < h) (hy : 0 < Y)
    (hd : Gauss.SmallDivisor h) (hw : c.IsOrdinary W) :
    Reference h Y (system p) (ends h F p) (c.D.F.lift W) := by
  refine ⟨a.collar hy,⟨hw.lifted_entire c.N,?_,?_⟩,hw.lifted_det⟩
  · intro z
    rw [one_smul]
    exact SmoothCylinder.Frame.Ordinary.lifted_shift c.N W z
  obtain ⟨R,hR⟩ := a.agree hh hd c
  obtain ⟨b,S,_,hS⟩ := AntiDecay.ordinary_bound c hh hw
  refine ⟨max R S,b,fun z hz => ?_⟩
  rw [change,← hR z (max_le_iff.mp hz).1,SmoothCylinder.Frame.lift,← mul_assoc,
    adj_left (c.D.F.unimodular z),one_mul]
  exact hS z (max_le_iff.mp hz).2

/-- Duplicating the column embeds the twisted section into a matrix.
There is no assumption of invertibility for the compared solutions. -/
def copy (v : Vec) : Mat := Matrix.of fun i _ => v i
def anti (c : Build h p) (u : ℂ → Vec) (z : ℂ) := copy (AntiDecay.lift c u z)

theorem copy_norm (v : Vec) : ‖copy v‖ ≤ ‖v‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg _)]
  exact fun i _ => norm_le_pi_norm v i

theorem anti_ne (hu : ∀ z, u z ≠ 0) (z : ℂ) : anti c u z ≠ 0 := by
  intro he
  exact AntiDecay.lift_ne c hu z (congrArg (fun A : Mat => A.col 0) he)

theorem Valid.anti (a : Valid h Y F p) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hu : FrameSection.Regular c.D.atlas u) (hi : FrameSection.Vanishes u) :
    Solution h (system p) (ends h F p) (-1) (Stability.anti c u) := by
  refine ⟨?_,?_,?_⟩
  · apply entire_iff.mpr
    intro i j z
    exact differentiableAt_pi.mp (AntiDecay.lift_analytic c hu z).differentiableAt i
  · intro z
    rw [Stability.anti,AntiDecay.lift_input,neg_mulVec,neg_one_smul]
    rfl
  obtain ⟨R,hR⟩ := a.agree hh hd c
  obtain ⟨b,S,hb,hS⟩ := AntiDecay.twisted_section hh (c.D.analytic_zero hu) hi
  refine ⟨max R S,b,fun z hz => ?_⟩
  have he : Stability.anti c u z = c.D.F.E z * copy (half h z • u (project h z)) := by
    change copy (half h z • (c.D.F.E z *ᵥ u (project h z))) = _
    rw [← Matrix.mulVec_smul]
    rfl
  rw [change,he,← hR z (max_le_iff.mp hz).1,← mul_assoc,adj_left (c.D.F.unimodular z),one_mul]
  apply (copy_norm _).trans
  rw [norm_smul]
  apply (hS z (max_le_iff.mp hz).2).trans
  apply mul_le_of_le_one_right hb.le
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by
    exact neg_nonpos.mpr (by positivity)) hh.le)

end CriticalAMO.Stability
