module

public import AA_AntiDecayWindow
public import AA_AntiDecayHarperRows

/-! # Recover the relative frame with a single common base point (R7) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix HalfShift HalfShift.Chart Monodromy RealUpper
open Tangent (Mat)
open scoped Real

variable {h e k δ : ℝ} {s l y : ℂ} {W : ℂ → Mat}

theorem divisor_bound (hh : 0 < h) (hy : |y.re| ≤ h) :
    ‖divisor h y‖ ≤ (Real.exp π / π) * h := by
  have hr : |(scale h * y).re| ≤ π := by
    rw [scale_real,Complex.re_ofReal_mul,abs_mul,abs_of_pos (by positivity : 0 < π/h)]
    exact (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ π/h)).trans_eq
      (div_mul_cancel₀ _ hh.ne')
  have hn : ‖Complex.sinh (scale h * y)‖ ≤ Real.exp π := by
    rw [Complex.sinh,norm_div,Complex.norm_ofNat,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_exp,Complex.norm_exp,Complex.neg_re,mul_two]
    exact add_le_add (Real.exp_le_exp.mpr ((le_abs_self _).trans hr))
      (Real.exp_le_exp.mpr ((neg_le_abs _).trans hr))
  rw [divisor,norm_div,show ‖scale h‖ = π/h by
    rw [scale_real,Complex.norm_real,Real.norm_of_nonneg (by positivity)]]
  exact (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ π/h)).trans_eq
    (by rw [div_div_eq_mul_div]; ring)

def rows (h : ℝ) (f : Fin 2 → ℂ → ℂ) (y : ℂ) : Mat :=
  Matrix.of fun i j => f j (if i = 0 then y else y + pt 0 h)

variable (p : Construction h e s k)

theorem rows_eq (hh : 0 < h) (hs : Surface e s k) (W : ℂ → Mat) (l y : ℂ) :
    rows h (scalarRow p W l) y = normalized p W l y := by
  ext i j
  fin_cases i
  · rfl
  exact (normalized_second p hh hs W l y j).symm

def original (W : ℂ → Mat) (y : ℂ) := base k * p.D.F.lift W (point h y)

def relativeInput (W : ℂ → Mat) (y : ℂ) :=
  original p W y * (original p W 0)⁻¹

theorem original_det (hw : Ordinary p W) (y : ℂ) :
    (original p W y).det = (base k).det := by simp [original,det_mul,hw.lifted_det]

theorem relativeInput_det (hw : Ordinary p W) (y : ℂ) :
    (relativeInput p W y).det = 1 := by
  rw [relativeInput,det_mul,det_nonsing_inv,original_det p hw,original_det p hw,
    Ring.inverse_eq_inv,mul_inv_cancel₀ (base_unit k).ne_zero]

theorem left_recover (W : ℂ → Mat) (hy : (U e s k l).val h (y + pt 0 h) ≠ 0) :
    shearBase (-l) * gauge (U e s k l) (V s k l) h y * rawC p W l y = original p W y := by
  rw [rawC,← mul_assoc,mul_assoc (shearBase (-l)),gauge_cancel _ hy,mul_one,physical,
    ← mul_assoc,shear_cancel,one_mul,original]

theorem right_recover (hw : Ordinary p W) (hh : 0 < h) (hv : Valid (U e s k l) h) :
    (rawC p W l 0)⁻¹ * gaugeInv (U e s k l) (V s k l) h 0 * shearBase l =
      (original p W 0)⁻¹ := by
  have hu : IsUnit (original p W 0).det := by rw [original_det p hw]; exact base_unit _
  have hx : ((rawC p W l 0)⁻¹ * gaugeInv (U e s k l) (V s k l) h 0 * shearBase l) *
      original p W 0 = 1 := by
    rw [mul_assoc,mul_assoc]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (rawC_inv p hw (hv.base hh)))
  rw [← one_mul (original p W 0)⁻¹,← hx,mul_assoc _ (original p W 0),
    mul_nonsing_inv _ hu,mul_one]

def reconstruct (h : ℝ) (l : ℂ) (A D₀ : Laurent) (f : Fin 2 → ℂ → ℂ) (y : ℂ) :=
  divisor h y • (shearBase (-l) * gauge A D₀ h y * rows h f y *
    gaugeInv A D₀ h 0 * shearBase l)

theorem recover (hw : Ordinary p W) (hh : 0 < h) (hs : Surface e s k)
    (hv : Valid (U e s k l) h) (hy : (U e s k l).val h (y + pt 0 h) ≠ 0)
    (hd : divisor h y ≠ 0) :
    relativeInput p W y = reconstruct h l (U e s k l) (V s k l) (scalarRow p W l) y := by
  rw [reconstruct,rows_eq p hh hs,normalized,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    smul_inv_smul₀ hd,anchored,← mul_assoc _ (rawC p W l y),left_recover p W hy]
  rw [mul_assoc (original p W y),mul_assoc (original p W y),right_recover p hw hh hv]
  rfl

/-- Every R7 sample is clear of the poles and the companion
denominator. The upper sample is on the opposite interpolating strip. -/
theorem window_recover (hw : Ordinary p W) (hh : 0 < h) (hs : Surface e s k)
    (w : Window h δ e (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e))
    (hy : |y.im - -(h/2)| ≤ h/4) :
    relativeInput p W y = reconstruct h l (U e s k l) (V s k l) (scalarRow p W l) y ∧
      |(y + pt 0 h).im - h/2| ≤ h/4 := by
  have hd := Side.center_ne (h := h) (τ := -(h/2)) (.inl rfl) hh hy
  rw [abs_le] at hy
  refine ⟨recover p hw hh hs (w.valid hh) (w.denom hh (by linarith) (by linarith)) hd,?_⟩
  rw [Complex.add_im,pt_im,abs_le]
  constructor <;> linarith

end CriticalAMO.AntiDecay
