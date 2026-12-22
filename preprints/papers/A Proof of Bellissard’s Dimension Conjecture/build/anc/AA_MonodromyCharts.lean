module

public import AA_OrdinaryLaurent
public import AA_CylinderAnti
public import AA_PhaseTransfer
public import AA_NormalTrace

/-! # Monodromy charts of the actual critical Laurent family

The base full-measure set is chosen before any surface parameters.
The ordinary chart retains the transposed output coefficients. The
other chart has a minus sign and an explicit shifted Harper matrix.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter MeasureTheory
open Tangent (Mat)
open RealUpper SmoothCylinder
open SmoothCylinder.Frame.Ordinary (center residue output)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise
open Complex (I)

variable {h e k r R : ℝ} {s : ℂ} {M W B : ℂ → Mat} {A P Q : Mat}

/-- Coefficients are recorded in the direction of the next input,
not in the direction of right multiplication of the frame. -/
structure FirstSolution (h : ℝ) (M B : ℂ → Mat) (A P Q : Mat) : Prop where
  entire : Differentiable ℂ B
  det : ∀ z, (B z).det = 1
  real : ∀ z, (B (conj z)).map (starRingEnd ℂ) = B z
  input : ∀ z, B (z+h) = M z * B z
  output : ∀ z, B (z+1) = B z * (A - project h z • P - (project h z)⁻¹ • Q)ᵀ
  data : Normal.Data A P Q

theorem transpose_data (ha : Normal.Data A P Q) : Normal.Data Aᵀ Pᵀ Qᵀ := by
  refine ⟨congrArg Matrix.transpose ha.real,by simpa using ha.lower,by simpa using ha.trace,
    by simpa using ha.singular,congrArg Matrix.transpose ha.conjugate,fun t ht => ?_⟩
  simpa using congrArg Matrix.det (show (A - t • P - t⁻¹ • Q)ᵀ =
    Aᵀ - t • Pᵀ - t⁻¹ • Qᵀ by simp) |>.symm.trans
      ((det_transpose _).trans (ha.unit t ht))

theorem first_solution (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    {F : SmoothCylinder.Frame h (realTransfer e s k)}
    (N : F.Normalized r R) (hf : CriticalAMO.Frame.Framed (F.capped r R))
    (w : F.Ordinary r R W) :
    FirstSolution h (realTransfer e s k) (F.lift W) (center F W)ᵀ
      ((residue W).map (starRingEnd ℂ))ᵀ (residue W)ᵀ := by
  have hi := SmoothCylinder.Frame.Ordinary.lifted_shift N W
  have ho (z : ℂ) : F.lift W (z+1) = F.lift W z *
      (center F W - project h z • (residue W).map (starRingEnd ℂ) -
        (project h z)⁻¹ • residue W) := by
    rw [w.unit_shift N,w.expansion N hf _ (project_ne h z)]
  have hd := RealWinding.transfer_det_ge_one hs he hh (w.lifted_entire N) w.lifted_det
    (w.lifted_real N hf) hi ho
  refine ⟨w.lifted_entire N,w.lifted_det,w.lifted_real N hf,hi,fun z => ?_,transpose_data ?_⟩
  · simpa using ho z
  refine ⟨w.center_real N hf,hd,w.residue_trace,w.residue_det,rfl,fun t ht => ?_⟩
  rw [← w.expansion N hf t ht,w.output_det]

/-- The actual Gaussian end, the sealed cylinder and the selected
solution refer to the same frame. In particular agreement at the two
ends has not been discarded when passing to the alternative. -/
structure Construction (h e : ℝ) (s : ℂ) (k : ℝ) where
  germ : ℂ → Mat
  germ_spec : LaurentEnd.IsNormalized e s (I*k) (Cohomology.rotation h) germ
  level : ℝ
  upper : GaussianEnd.OnUpper e s (I*k) h level (GaussianEnd.upper germ h)
  D : Sealed h (realTransfer e s k) (realFrame k (GaussianEnd.upper germ h))
    (Reflected.mirror (realFrame k (GaussianEnd.upper germ h)))
  N : D.F.Normalized (D.δ/2) (2*D.δ⁻¹)

theorem construct (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : Nonempty (Construction h e s k) := by
  obtain ⟨G,Y,hg,hu⟩ := GaussianEnd.upper_solution (e := e) (s := s) (t := I*k) hd he
  obtain ⟨D,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,-⟩ :=
    Reflected.normalized_fields hh (RealUpper.entire e s k) (RealUpper.periodic e s k)
      (RealUpper.real hs he) (upper_adjusted hu)
  exact ⟨⟨G,hg,Y,hu,D,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩⟩

def Charts (h : ℝ) (M : ℂ → Mat) : Prop :=
  (∃ B A P Q, FirstSolution h M B A P Q) ∨ ∃ B E D, AntiSolution h M B E D

theorem charts (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : Charts h (realTransfer e s k) := by
  obtain ⟨c⟩ := construct hs he hh hd
  rcases c.N.lifted_alternative with hf|ha
  · obtain ⟨W,hw⟩ := SmoothCylinder.Frame.ordinary_exists hf
    exact .inl ⟨_,_,_,_,first_solution hs he hh c.N hf hw⟩
  exact .inr ha

theorem ae_good_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ,
    0 < Gauss.step^[i] x ∧ Gauss.SmallDivisor (Gauss.step^[i] x) := by
  have h : ∀ᵐ x ∂Gauss.law, ∀ i : ℕ, 0 < Gauss.step^[i] x :=
    ae_all_iff.mpr fun i => (Gauss.measurePreserving_step.iterate i).quasiMeasurePreserving.ae
      (Gauss.ae_mem.mono fun _ hx => hx.1)
  filter_upwards [Gauss.frequencies_ac.ae_le h,Gauss.ae_smallDivisor_tails] with x hp hs i
  exact ⟨hp i,hs i⟩

theorem ae_charts : ∀ᵐ x ∂frequencies, ∀ i : ℕ, ∀ (e : ℝ) (s : ℂ) (k : ℝ),
    ‖s‖ = 1 → Surface e s k → Charts (Gauss.step^[i] x) (realTransfer e s k) :=
  ae_good_tails.mono fun _ hx i _ _ _ hs he => charts hs he (hx i).1 (hx i).2

end CriticalAMO.Monodromy
