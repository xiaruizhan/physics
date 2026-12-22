module

public import AA_OrdinaryPassage
public import AA_W1Surface
public import AA_W4Deck

/-! # The signed readout reverses under the simultaneous phase and coupling flip -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Monodromy ChartChoice CriticalAMO.Orientation
open RealWinding (mirror mirror_mul)
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {h : ℝ} {p q : Point} {A B : Family}

private theorem mirror_add (U V : Mat) : mirror (U+V) = mirror U + mirror V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror,RealWinding.flip,add_comm]

private theorem mirror_sub (U V : Mat) : mirror (U-V) = mirror U - mirror V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror,RealWinding.flip,sub_eq_add_neg,add_comm]

private theorem mirror_bracket (U V : Mat) :
    bracket (mirror U) (mirror V) = mirror (bracket U V) := by
  rw [bracket,bracket,mirror_sub,mirror_mul,mirror_mul]

private def reflect (b : Samples) : Samples :=
  (mirror b.1,mirror b.2.1,mirror b.2.2)

private theorem mirror_read (b : Samples) (hr : read b = params q) :
    read (reflect b) = params (Winding.Decode.flip q) := by
  have hx : X (reflect b) = mirror (X b) := (mirror_sub _ _).symm
  have hc : C (reflect b) = mirror (C b) := (mirror_add _ _).symm
  have hy : Y (reflect b) = mirror (Y b) := by
    rw [Y,hc,Y,mirror_sub,mirror_add]
    rfl
  have hk : K (reflect b) = -K b := by
    rw [K,K,hx,hy,mirror_bracket]
    simp [mirror,RealWinding.flip]
  have hs : S (reflect b) = -S b := by
    rw [S,S,hx,hc,mirror_bracket,mirror_bracket]
    simp [mirror,RealWinding.flip]
  have he : E (reflect b) = E b := by simp [E,reflect,mirror,RealWinding.flip,trace_fin_two]
  have ht : kSq (reflect b) = kSq b := by
    rw [kSq,kSq,hy]
    simp [mirror,RealWinding.flip,det_fin_two]
  have hf : factor (reflect b) = factor b := by simp [factor,D,hk,hs,ht,he]
  have hu := congrArg (fun z : Params => (z.1,-z.2.1,-z.2.2)) hr
  simpa [Orientation.read,hf,he,hk,hs,ht,neg_div,params,Winding.Decode.flip,add_comm] using hu

private theorem mirror_right (hm : ∀ z, signBasis * B z = A z * signBasis)
    (ha : ∀ z, (A z).det = 1) (hb : ∀ z, (B z).det = 1) (z : ℂ) :
    right B z = mirror (right A z) := by
  have hc := read_right (fun w => (ha w).trans_ne one_ne_zero) hm
    (P := fun w => (A w)⁻¹ * A (w+1)) (Q := fun w => (B w)⁻¹ * B (w+1))
    (fun w => by rw [← mul_assoc,mul_nonsing_inv _ (by simp [ha]),one_mul])
    (fun w => by rw [← mul_assoc,mul_nonsing_inv _ (by simp [hb]),one_mul]) z
  have hr : (B z)⁻¹ * B (z+1) = signBasis * ((A z)⁻¹ * A (z+1)) * signBasis := by
    rw [mul_assoc, hc, ← mul_assoc,show signBasis * signBasis = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [signBasis,Matrix.mul_apply,Fin.sum_univ_two],
      one_mul]
  rw [right,hr,right]
  generalize (A z)⁻¹ * A (z+1) = U
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [mirror,RealWinding.flip,transpose_apply,Matrix.mul_apply,Fin.sum_univ_two] <;>
    simp [signBasis]

theorem flip_readout (hm : ∀ z, signBasis * B z = A z * signBasis)
    (ha : ∀ z, (A z).det = 1) (hb : ∀ z, (B z).det = 1)
    (hr : read (samples h A) = params q) :
    read (samples h B) = params (Winding.Decode.flip q) := by
  have ht : samples h B = reflect (samples h A) := by simp [samples,reflect,mirror_right hm ha hb]
  rw [ht]
  exact mirror_read _ hr


end CriticalAMO.Stability
