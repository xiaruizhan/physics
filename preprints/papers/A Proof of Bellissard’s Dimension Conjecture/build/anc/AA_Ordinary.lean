module

public import AA_FrameEvaluation

/-! # Real holomorphic fundamental matrix in the ordinary chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder.Frame
open Filter Matrix FrameSection
open Tangent (Mat)
open CriticalAMO.Frame (Framed Whole VolumeFrame)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h r R : ℝ} {M W : ℂ → Mat} {F : Frame h M}

def lift (F : Frame h M) (W : ℂ → Mat) (z : ℂ) := F.E z * W (project h z)

structure Ordinary (F : Frame h M) (r R : ℝ) (W : ℂ → Mat) : Prop where
  whole : ∀ j, Whole (F.capped r R) (fun t => (W t).col j)
  base : F.E 0 * W 1 = 1

theorem col_product (P Q : Mat) (j : Fin 2) : (P * Q).col j = P *ᵥ Q.col j := rfl

theorem det_col (P : Mat) :
    P.det = CriticalAMO.Frame.wedge (P.col 0) (P.col 1) := by
  simp [CriticalAMO.Frame.wedge,det_fin_two,mul_comm]

theorem ordinary_exists (hf : Framed (F.capped r R)) : ∃ W, F.Ordinary r R W := by
  choose u hu he using fun j => hf.exists_value 1 (((F.E 0)⁻¹).col j)
  let W : ℂ → Mat := fun t => Matrix.of fun i j => u j t i
  have h : W 1 = (F.E 0)⁻¹ := by
    ext i j
    exact congrFun (he j) i
  exact ⟨W,fun j => hu j,by rw [h,mul_nonsing_inv _ (by simp [F.unimodular])]⟩

namespace Ordinary
variable (P : F.Ordinary r R W)
include P

theorem det (t : ℂ) : (W t).det = 1 := by
  have ha : VolumeFrame (F.capped r R) := fun z => .of_forall (F.capped_det r R z)
  have h := congrArg Matrix.det P.base
  rw [det_mul,F.unimodular,one_mul,det_one] at h
  rw [det_col, (P.whole 0).pair ha (P.whole 1) t 1, ← det_col, h]

theorem lifted_det (z : ℂ) : (F.lift W z).det = 1 := by
  rw [lift,det_mul,F.unimodular,P.det,one_mul]

theorem columns_ne (j : Fin 2) : ∃ k, CriticalAMO.Frame.wedge ((W 0).col j) ((W 0).col k) ≠ 0 := by
  have h := P.det 0
  rw [det_col] at h
  fin_cases j
  · exact ⟨1,h.trans_ne one_ne_zero⟩
  · refine ⟨0,?_⟩
    change CriticalAMO.Frame.wedge ((W 0).col 1) ((W 0).col 0) ≠ 0
    unfold CriticalAMO.Frame.wedge at *
    intro h'
    have he : (1:ℂ) = 0 := by linear_combination -h - h'
    exact one_ne_zero he

variable (N : F.Normalized r R)
include N

theorem real_base (j : Fin 2) : N.reality.J 1 ((W 1).col j) = (W 1).col j := by
  have he := N.E_J 0 ((W 1).col j)
  rw [map_zero,show project (h : ℝ) 0 = 1 by simp [project_exp],← col_product,P.base] at he
  apply mulVec_injective_of_det_ne_zero ((F.unimodular 0).trans_ne one_ne_zero)
  change F.E 0 *ᵥ F.J 1 _ = _
  rw [he,← col_product,P.base]
  ext i
  simp [Matrix.one_apply]

theorem lifted_real (hf : Framed (F.capped r R)) (z : ℂ) :
    (F.lift W (conj z)).map (starRingEnd ℂ) = F.lift W z := by
  have ha : VolumeFrame (F.capped r R) := fun t => .of_forall (F.capped_det r R t)
  ext i j
  obtain ⟨k,hk⟩ := P.columns_ne j
  have hx := hf.fixed ha N.reality (P.whole j) (P.whole k) hk
    (P.real_base N j) _ (project_ne h z)
  rw [← project_conj] at hx
  have he := N.E_J z ((W (project h (conj z))).col j)
  change F.J _ _ = _ at hx
  rw [hx] at he
  exact congrFun he.symm i

theorem lifted_entire : Differentiable ℂ (F.lift W) := by
  apply entire_iff.mpr
  intro i j z
  have hc := F.capped_pullback N.freq N.entire N.inner N.outer N.ends
    (P.whole j).regular z
  exact differentiableAt_pi.mp hc.differentiableAt i

theorem near_top : AnalyticAt ℂ W 0 := by
  have hc : inCap r R 0 := Or.inl (by simpa using N.inner.le)
  apply AnalyticAt.pi (f := fun i t => W t i)
  intro i
  apply AnalyticAt.pi (f := fun j t => W t i j)
  intro j
  exact (analyticAt_pi_iff (f := fun i t => W t i j)).mp
    (F.analytic_on_cap (P.whole j).regular hc) i

omit P in
theorem lifted_shift (W : ℂ → Mat) (z : ℂ) : F.lift W (z+h) = M z * F.lift W z := by
  rw [lift,project_shift N.freq,F.shift,lift,mul_assoc]

def output (F : Frame h M) (W : ℂ → Mat) (t : ℂ) :=
  (W t)⁻¹ * F.L t * W (project h 1 * t)

omit N in
theorem output_det (t : ℂ) : (output F W t).det = 1 := by
  simp [output,det_mul,P.det,F.L_det]

theorem unit_shift (z : ℂ) :
    F.lift W (z+1) = F.lift W z * output F W (project h z) := by
  rw [lift,lift,project_add_one,output,← mul_assoc,← mul_assoc,
    mul_assoc (F.E z) (W _),mul_nonsing_inv _ (by simp [P.det]),mul_one,N.E_L]

theorem output_project (z : ℂ) :
    output F W (project h z) = (F.lift W z)⁻¹ * F.lift W (z+1) := by
  rw [P.unit_shift N,← mul_assoc,nonsing_inv_mul _ (by simp [P.lifted_det]),one_mul]

theorem output_regular {t : ℂ} (ht : t ≠ 0) : AnalyticAt ℂ (output F W) t := by
  have he := P.lifted_entire N
  have hd : Differentiable ℂ (fun z => (F.lift W z)⁻¹ * F.lift W (z+1)) :=
    entire_mul (entire_inv he P.lifted_det)
      (he.comp (show Differentiable ℂ (fun z : ℂ => z+1) by fun_prop))
  apply ((hd.analyticAt _).fun_comp (sheet_analytic h ht)).congr
  filter_upwards [continuousAt_id.eventually_ne ht] with a ha
  have hx := P.output_project N (sheet h t a)
  rw [project_sheet N.freq ht (show a ≠ 0 from ha)] at hx
  exact hx.symm

theorem output_real (hf : Framed (F.capped r R)) {t : ℂ} (ht : t ≠ 0) :
    (output F W (FrameWronskian.reflect t)).map (starRingEnd ℂ) = output F W t := by
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_,project_sheet N.freq ht ht⟩
  have he := congrArg (fun A : Mat => A.map (starRingEnd ℂ)) (P.unit_shift N (conj z))
  simp only [Matrix.map_mul,show conj z + 1 = conj (z+1) by simp, P.lifted_real N hf] at he
  rw [← project_conj,P.output_project N z,he,← mul_assoc,
    nonsing_inv_mul _ (by simp [P.lifted_det]),one_mul]

end Ordinary
end CriticalAMO.SmoothCylinder.Frame
