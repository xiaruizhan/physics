module

public import AA_AntiDecayCompanion

/-! # Explicit Harper data and reconstruction, with s = −1

The unreduced real frame and the input frame differ by the scalar 2.
The companion gauge is the constant involution diag(1,−1), hence
off-diagonal entries alone acquire a minus sign in R7.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix HalfShift HalfShift.Chart Monodromy RealUpper
open Tangent (Mat)
open scoped Real

variable {h e τ : ℝ} {W : ℂ → Mat} {y : ℂ}

theorem harper_valid (h e : ℝ) : Valid (U e (-1) 0 0) h := by
  intro τ _ x
  simp [U,B,Laurent.val]

theorem harper_ratio (h e : ℝ) : ratio (U e (-1) 0 0) h 0 = fun _ => 1 := by
  funext z
  simp [ratio,U,B,Laurent.val]

theorem harper_companion (h e : ℝ) :
    companion (U e (-1) 0 0) (V (-1) 0 0) h 0 e = Harper.diagonal h e := by
  funext z
  simp [companion,V,D,Laurent.val,Harper.coeff]

def flip : Mat := !![1,0;0,-1]

theorem flip_mul : flip * flip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip,Matrix.mul_apply,Fin.sum_univ_two]

theorem flip_entries (A : Mat) (i j : Fin 2) :
    (flip * A * flip) i j = if i = j then A i j else -A i j := by
  fin_cases i <;> fin_cases j <;>
    simp [flip,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

variable (p : Construction h e (-1) 0)

theorem harper_row_regularized (hw : Ordinary p W) (hh : 0 < h) (hsmall : h < 1/8)
    (ht : Side h τ) (j : Fin 2) :
    ∃ u, Regularized h τ (fun _ => 1) (Harper.diagonal h e) (scalarRow p W 0 j) u j := by
  have hs : Surface e (-1) 0 := by simp [Surface]
  simpa only [harper_ratio,harper_companion] using
    row_regularized p hh hsmall hs hw (harper_valid h e) ht j

theorem harper_rows (hh : 0 < h) (hsmall : h < 1/8) (he : -1 < e) :
    ∃ W, Ordinary p W ∧ ∀ τ, Side h τ → ∀ j,
      ∃ u, Regularized h τ (fun _ => 1) (Harper.diagonal h e) (scalarRow p W 0 j) u j := by
  obtain ⟨W,hw⟩ := harper_ordinary p hh hsmall he (by simp)
  exact ⟨W,hw,fun _ ht j => harper_row_regularized p hw hh hsmall ht j⟩

theorem harper_rawC (W : ℂ → Mat) (y : ℂ) :
    rawC p W 0 y = (2:ℂ) • (flip * p.D.F.lift W (point h y)) := by
  have hp : gaugeInv (U e (-1) 0 0) (V (-1) 0 0) h y = flip := by
    simp [U,B,V,D,gaugeInv,flip,Laurent.val]
  have hb : base 0 = (2 : ℂ) • (1 : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [base,ConePositive.r] <;> norm_num
  have hl : shearBase 0 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [shearBase]
  rw [rawC,hp,physical,hl,hb,one_mul,smul_mul_assoc,one_mul,mul_smul_comm]

theorem harper_relative (hw : Ordinary p W) (hh : 0 < h) (y : ℂ) :
    p.D.F.lift W (point h y) * (p.D.F.lift W (point h 0))⁻¹ =
      flip * anchored p W 0 y * flip := by
  have hu := isUnit_iff_ne_zero.mpr (rawC_inv p hw ((harper_valid h e).base hh))
  have hx : anchored p W 0 y * rawC p W 0 0 = rawC p W 0 y := by
    rw [anchored,mul_assoc,nonsing_inv_mul _ hu,mul_one]
  rw [harper_rawC,harper_rawC,mul_smul_comm] at hx
  have hz := smul_right_injective Mat (by norm_num : (2:ℂ) ≠ 0) hx
  have hz' := congrArg (fun A : Mat => flip * A) hz
  simp only [← mul_assoc,flip_mul,one_mul] at hz'
  rw [← hz',mul_assoc,mul_nonsing_inv _ (by simp [hw.lifted_det]),mul_one]

/-- R7, in the original real basis, for both rows and both columns. -/
theorem harper_recover (hw : Ordinary p W) (hh : 0 < h) (hy : divisor h y ≠ 0)
    (i j : Fin 2) :
    (p.D.F.lift W (point h y) * (p.D.F.lift W (point h 0))⁻¹) i j =
    (if i = j then divisor h y else -divisor h y) *
      scalarRow p W 0 j (if i = 0 then y else y + pt 0 h) := by
  have hx : anchored p W 0 y = divisor h y • normalized p W 0 y := by
    rw [normalized,smul_inv_smul₀ hy]
  have hu (i : Fin 2) : normalized p W 0 y i j =
      scalarRow p W 0 j (if i = 0 then y else y + pt 0 h) := by
    fin_cases i
    · rfl
    exact normalized_second p hh (by simp [Surface]) W 0 y j
  rw [harper_relative p hw hh,flip_entries,hx,Matrix.smul_apply,smul_eq_mul,hu]
  split <;> simp

end CriticalAMO.AntiDecay
