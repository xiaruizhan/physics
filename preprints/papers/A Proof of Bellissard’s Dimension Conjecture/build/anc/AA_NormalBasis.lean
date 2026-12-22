module

public import AA_NormalTrace

/-! # Explicit bases for the two cases of the ordinary chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Normal
open Tangent Matrix

abbrev Vec := Fin 2 → ℂ

def cols (v w : Vec) : Mat := !![v 0,w 0;v 1,w 1]

private theorem evaluate (v w x : Vec) :
    cols v w *ᵥ x = x 0 • v + x 1 • w := by
  ext i
  fin_cases i <;> simp [cols, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem independent {v w : Vec} {P : Mat}
    (hv : P *ᵥ v ≠ 0) (hw : w ≠ 0) (h : P *ᵥ w = 0) :
    (cols v w).det ≠ 0 := by
  rw [← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
  intro x y he
  rw [evaluate, evaluate] at he
  have hk := congrArg P.mulVec he
  simp only [mulVec_add, mulVec_smul, h, smul_zero, add_zero] at hk
  have h₀ := smul_left_injective ℂ hv hk
  rw [h₀] at he
  have h₁ := smul_left_injective ℂ hw (add_left_cancel he)
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private theorem columns_map {A : Mat} {v w : Vec} {a b c d : ℂ}
    (hv : A *ᵥ v = a • v + c • w) (hw : A *ᵥ w = b • v + d • w) :
    A * cols v w = cols v w * !![a,b;c,d] := by
  ext i j
  have h₁ := congrFun hv i
  have h₂ := congrFun hw i
  fin_cases i <;> fin_cases j <;>
    simp [cols, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂ ⊢
  · linear_combination h₁
  · linear_combination h₂
  · linear_combination h₁
  · linear_combination h₂

private theorem eigen {P : Mat} (hp : P * P = P) (ht : P.trace = 1) :
    ∃ v : Vec, v ≠ 0 ∧ P *ᵥ v = v := by
  have hn : ∃ i, P *ᵥ Pi.single i 1 ≠ 0 := by
    by_contra! h
    have he : P = 0 := Matrix.ext_of_mulVec_single fun i =>
      (h i).trans (zero_mulVec _).symm
    simp [he] at ht
  obtain ⟨i,hi⟩ := hn
  exact ⟨_,hi,by rw [mulVec_mulVec,hp]⟩

namespace Data
variable {C P Q : Mat} (D : Data C P Q)
include D

/-- For t ≠ 0 use v in im Q and w = (Pv−v)/t. -/
theorem projection_basis {t : ℂ} (ht : t ≠ 0) (hd : 1 - t^2 = C.det) :
    ∃ B : Mat, B.det ≠ 0 ∧ change B P = p0 t ∧ change B Q = q0 t := by
  obtain ⟨v,hv,hq⟩ := eigen D.Q_idem D.trace
  let w := t⁻¹ • (P *ᵥ v - v)
  have he : Q *ᵥ (P *ᵥ v) = C.det • v := by
    calc
      _ = (Q*P*Q) *ᵥ v := by rw [← mulVec_mulVec,hq,mulVec_mulVec]
      _ = _ := by rw [sandwich Q P D.singular,trace_mul_comm,D.constraints.1,smul_mulVec,hq]
  have hQ : Q *ᵥ w = (-t) • v := by
    unfold w
    rw [mulVec_smul, mulVec_sub, he, hq]
    rw [show C.det • v - v = (C.det-1) • v by rw [sub_smul,one_smul], smul_smul, ← hd]
    congr 1
    field_simp
    ring
  have hw : w ≠ 0 := fun h => smul_ne_zero (neg_ne_zero.mpr ht) hv
    (hQ.symm.trans (by rw [h,mulVec_zero]))
  have hP : P *ᵥ w = 0 := by
    unfold w
    rw [mulVec_smul,mulVec_sub,mulVec_mulVec,D.P_idem,sub_self,smul_zero]
  have hv' : P *ᵥ v ≠ 0 := fun h => smul_ne_zero D.det_ne hv
    (he.symm.trans (by rw [h,mulVec_zero]))
  have hb := independent hv' hw hP
  refine ⟨cols v w,hb,(change_eq hb).mpr ?_,(change_eq hb).mpr ?_⟩
  · apply columns_map
    · rw [one_smul]
      unfold w
      rw [smul_inv_smul₀ ht,add_comm,sub_add_cancel]
    · simp [hP]
  · apply columns_map
    · simp [hq]
    · simp [hQ]

/-- At the Harper point use v in im P and w = Cv−tr(C)v.
Cayley–Hamilton gives Cw = −v without dividing by a degenerating t. -/
theorem harper_basis (hd : C.det = 1) :
    ∃ B : Mat, B.det ≠ 0 ∧ change B P = p0 0 ∧
      change B C = c0 C.trace (-1) 0 := by
  obtain ⟨v,hv,hp⟩ := eigen D.P_idem D.traceP
  let w := C *ᵥ v - C.trace • v
  have hw : C *ᵥ w = -v := by
    unfold w
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,CH,hd,one_smul,sub_mulVec,smul_mulVec,
      one_mulVec,sub_right_comm,sub_self,zero_sub]
  have hw₀ : w ≠ 0 := fun h => neg_ne_zero.mpr hv
    (hw.symm.trans (by rw [h,mulVec_zero]))
  have hp' : P *ᵥ w = 0 := by
    unfold w
    have he : P *ᵥ (C *ᵥ v) = C.trace • v := by
      calc
        _ = (P*C*P) *ᵥ v := by rw [← mulVec_mulVec,hp,mulVec_mulVec]
        _ = _ := by rw [sandwich P C D.detP,trace_mul_comm,D.constraints.2.1,smul_mulVec,hp]
    rw [mulVec_sub,he,mulVec_smul,hp,sub_self]
  have hb := independent (hp.trans_ne hv) hw₀ hp'
  refine ⟨cols v w,hb,(change_eq hb).mpr ?_,(change_eq hb).mpr ?_⟩
  · apply columns_map <;> simp [hp,hp']
  · apply columns_map
    · simp [w]
    · simp [hw]

end Data
end CriticalAMO.Normal
