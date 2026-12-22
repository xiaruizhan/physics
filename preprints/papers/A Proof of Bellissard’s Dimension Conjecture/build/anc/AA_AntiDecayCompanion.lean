module

public import AA_AntiDecayOrdinary

/-! # The companion gauge and the two signs in (R2–R4)

One only needs the polynomial inverse gauge. The lower row recovers
the first row one step back without dividing by another entry.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix RealUpper Monodromy HalfShift HalfShift.Chart
open FrameSection (Vec)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real Matrix.Norms.Elementwise

variable {h e k τ : ℝ} {s l y : ℂ} {W : ℂ → Mat}

def gaugeInv (U V : Laurent) (h : ℝ) (y : ℂ) : Mat :=
  !![1,0;V.val h (y + pt 0 h),-U.val h (y + pt 0 h)]

def gauge (U V : Laurent) (h : ℝ) (y : ℂ) : Mat :=
  let b := U.val h (y + pt 0 h)
  !![1,0;V.val h (y + pt 0 h)/b,-1/b]

def companionMatrix (b E : ℂ → ℂ) (z : ℂ) : Mat := !![E z,-b z;1,0]

def Valid (U : Laurent) (h : ℝ) : Prop :=
  ∀ τ : ℝ, |τ| ≤ h/2 → ∀ x : ℝ, U.val h ((x + pt 0 τ) + pt 0 h) ≠ 0

theorem Valid.base {U : Laurent} (hv : Valid U h) (hh : 0 < h) :
    U.val h (0 + pt 0 h) ≠ 0 := by
  simpa using hv 0 (by rw [abs_zero]; positivity) 0

theorem gaugeInv_det (U V : Laurent) (h : ℝ) (y : ℂ) :
    (gaugeInv U V h y).det = -U.val h (y + pt 0 h) := by simp [gaugeInv,det_fin_two]

theorem gauge_cancel {U : Laurent} (V : Laurent) (hy : U.val h (y + pt 0 h) ≠ 0) :
    gauge U V h y * gaugeInv U V h y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gauge,gaugeInv,Matrix.mul_apply,Fin.sum_univ_two,hy]
  field_simp
  ring

theorem gauge_step_left (hs : Surface e s k) (l : ℂ) (h : ℝ) (y : ℂ) :
    let U := B e s (I*k) l
    let V := D s (I*k) l
    gaugeInv U V h (y + pt 0 (-h)) * system e s k l h y =
      !![Harper.diagonal h e y - V.val h y, U.val h y;1,0] := by
  have hd := system_det hs l h y
  have hp : y + pt 0 (-h) + pt 0 h = y := by simp [pt]
  rw [system_eq,det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeInv,hp,system_eq,Matrix.mul_apply,Fin.sum_univ_two] at hd ⊢
  · linear_combination hd
  · ring

theorem gauge_step_right (U V : Laurent) (e : ℂ) (h : ℝ) (y : ℂ)
    (hy : U.val h (y + pt 0 h) ≠ 0) :
    companionMatrix (ratio U h 0) (companion U V h 0 e) y * gaugeInv U V h y =
      !![Harper.diagonal h e y - V.val h y, U.val h y;1,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [companionMatrix,companion,ratio,Harper.coeff,gaugeInv,prev,
      Matrix.mul_apply,Fin.sum_univ_two,hy]

abbrev U (e : ℝ) (s : ℂ) (k : ℝ) (l : ℂ) := B e s (I*k) l
abbrev V (s : ℂ) (k : ℝ) (l : ℂ) := D s (I*k) l

variable (p : Construction h e s k)

def rawC (W : ℂ → Mat) (l y : ℂ) :=
  gaugeInv (U e s k l) (V s k l) h y * physical p W l y

def anchored (W : ℂ → Mat) (l y : ℂ) := rawC p W l y * (rawC p W l 0)⁻¹

def normalized (W : ℂ → Mat) (l y : ℂ) := (divisor h y)⁻¹ • anchored p W l y

def numeratorCol (W : ℂ → Mat) (l : ℂ) (j : Fin 2) (y : ℂ) := anchored p W l y 0 j

def scalarRow (W : ℂ → Mat) (l : ℂ) (j : Fin 2) (y : ℂ) := normalized p W l y 0 j

theorem row_eq (W : ℂ → Mat) (l : ℂ) (j : Fin 2) :
    scalarRow p W l j = weighted h (numeratorCol p W l j) := by
  funext z
  simp [scalarRow,weighted,normalized,numeratorCol,div_eq_mul_inv,mul_comm]

theorem numerator_eq (W : ℂ → Mat) (l : ℂ) (j : Fin 2) :
    numeratorCol p W l j = column p W l (rawC p W l 0)⁻¹ j := by
  funext z
  simp only [numeratorCol,anchored,column]
  rw [rawC,mul_assoc]
  simp [gaugeInv,Matrix.mul_apply,Fin.sum_univ_two]

theorem rawC_inv (hw : Ordinary p W) (hy : (U e s k l).val h (y + pt 0 h) ≠ 0) :
    (rawC p W l y).det ≠ 0 := by
  rw [rawC,det_mul,gaugeInv_det]
  exact mul_ne_zero (neg_ne_zero.mpr hy) (physical_det p hw _ _)

theorem anchored_zero (hw : Ordinary p W) (hv : Valid (U e s k l) h) (hh : 0 < h) :
    anchored p W l 0 = 1 :=
  mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (rawC_inv p hw (hv.base hh)))

theorem anchored_step (hs : Surface e s k) (W : ℂ → Mat)
    (hy : (U e s k l).val h (y + pt 0 h) ≠ 0) :
    anchored p W l (y + pt 0 (-h)) =
      -companionMatrix (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e) y *
        anchored p W l y := by
  have hc := gauge_step_left hs l h y
  dsimp only at hc
  simp only [anchored,rawC]
  rw [physical_shift,neg_mul,mul_neg,
    ← mul_assoc,hc,← gauge_step_right _ _ _ _ _ hy]
  simp only [mul_assoc,neg_mul]

theorem normalized_step (hh : 0 < h) (hs : Surface e s k) (W : ℂ → Mat)
    (hy : (U e s k l).val h (y + pt 0 h) ≠ 0) :
    normalized p W l (y + pt 0 (-h)) =
      companionMatrix (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e) y *
        normalized p W l y := by
  simp only [normalized,anchored_step p hs W hy,divisor_sub hh,inv_neg,neg_mul,neg_smul,
    smul_neg,neg_neg,mul_smul_comm]

/-- At the upper pole no condition at 2ih is needed. The second
coordinate follows from the determinant at ih, even if a companion
denominator one step further vanishes. -/
theorem anchored_second (hs : Surface e s k) (W : ℂ → Mat) (l y : ℂ) (j : Fin 2) :
    anchored p W l y 1 j = -numeratorCol p W l j (y + pt 0 h) := by
  have hc := gauge_step_left hs l h (y + pt 0 h)
  dsimp only at hc
  rw [succ_prev] at hc
  have hx := physical_shift p W l (y + pt 0 h)
  rw [succ_prev] at hx
  rw [anchored,rawC,hx,neg_mul,mul_neg,← mul_assoc,hc,numerator_eq,column]
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]

theorem normalized_second (hh : 0 < h) (hs : Surface e s k)
    (W : ℂ → Mat) (l y : ℂ) (j : Fin 2) :
    normalized p W l y 1 j = scalarRow p W l j (y + pt 0 h) := by
  rw [row_eq,weighted,divisor_add hh,normalized,Matrix.smul_apply,
    anchored_second p hs,smul_eq_mul,div_neg,mul_neg,div_eq_mul_inv,mul_comm]

theorem column_recurrence (hs : Surface e s k) (W : ℂ → Mat)
    (hy : (U e s k l).val h (y + pt 0 h) ≠ 0) (j : Fin 2) :
    Recurrence h (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e)
      (numeratorCol p W l j) y := by
  have hx := congrArg (fun A : Mat => A 0 j) (anchored_step p hs W hy)
  simp only [companionMatrix,neg_mul,Matrix.neg_apply,Matrix.mul_apply,
    Fin.sum_univ_two,anchored_second p hs] at hx
  rw [Recurrence,numeratorCol,hx]
  simp [numeratorCol]

theorem pole_data (hh : 0 < h) (hs : Surface e s k) (hw : Ordinary p W)
    (hv : Valid (U e s k l) h) (ht : Side h τ) (j : Fin 2) :
    numeratorCol p W l j 0 = (![1,0] : Vec) j ∧
    numeratorCol p W l j (pt 0 (2*τ)) =
      -residue τ (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e) j := by
  have h₀ := anchored_zero p hw hv hh
  refine ⟨?_,?_⟩
  · rw [numeratorCol,h₀]
    fin_cases j <;> simp [Matrix.one_apply]
  rcases ht with rfl|rfl
  · have hx := anchored_step p hs W (hv.base hh)
    rw [zero_add,h₀,mul_one] at hx
    rw [show 2 * -(h/2) = -h by ring,numeratorCol,hx]
    fin_cases j <;> simp [residue,show -(h/2) < 0 by linarith,companionMatrix]
  · have hx := anchored_second p hs W l 0 j
    rw [h₀,zero_add] at hx
    rw [show 2*(h/2) = h by ring,← neg_eq_iff_eq_neg.mpr hx]
    fin_cases j <;> simp [residue,show ¬ h/2 < 0 by linarith,Matrix.one_apply]

theorem row_regularized (hh : 0 < h) (hsmall : h < 1/8) (hs : Surface e s k)
    (hw : Ordinary p W) (hv : Valid (U e s k l) h) (ht : Side h τ) (j : Fin 2) :
    ∃ u, Regularized h τ (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e)
      (scalarRow p W l j) u j := by
  obtain ⟨h₀,hq⟩ := pole_data p hh hs hw hv ht j
  rw [row_eq]
  exact ⟨_,regularized hh hsmall ht (by rw [numerator_eq]; exact column_entire p hw _ _ _)
    (by rw [numerator_eq]; exact column_growth p hh hw _ _ _) h₀ hq
    (fun x => column_recurrence p hs W (hv τ (ht.abs_eq hh).le x) j)⟩

end CriticalAMO.AntiDecay
