module

public import AA_TransferSpectrum

/-! # Comparing exponential growth through a renormalization step -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter Set
open Tangent (Mat)
open FrameSection (Vec)
open scoped Topology Matrix.Norms.Elementwise

variable {h d D : ℝ} {M N : ℂ → Mat} {w : ℤ → Vec}

theorem action_bound (A : Mat) (v : Vec) : ‖A *ᵥ v‖ ≤ 2 * ‖A‖ * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,two_mul,add_mul]
  exact add_le_add (mul_le_mul (Matrix.norm_apply_le_norm _) (norm_le_pi_norm _ _)
    (norm_nonneg _) (norm_nonneg _)) (mul_le_mul (Matrix.norm_apply_le_norm _)
      (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _))

theorem Orbit.past_bound {x : ℝ} (hw : Orbit h x N w) (hn : SL N)
    (hD : 1 ≤ D) (hstep : ∀ x : ℝ, ∀ v : Vec, ‖(N x)⁻¹ *ᵥ v‖ ≤ D * ‖v‖)
    (m : ℕ) : ‖w (-(m : ℤ))‖ ≤ D^m * ‖w 0‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    let j : ℤ := -((m+1 : ℕ) : ℤ)
    have hj : j+1 = -(m : ℤ) := by dsimp [j]; omega
    have he := hstep (x+j*h) (w (j+1))
    rw [hw,mulVec_mulVec,nonsing_inv_mul _ (by rw [hn]; exact isUnit_one),one_mulVec,← hw,hj] at he
    rw [pow_succ',mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hD))

variable {x : ℝ}

/-- An expanding ray is enough. The uniformly bounded comparison on
a single compact interval need not have any frequency-uniform bound. -/
def Expands (h : ℝ) (M : ℂ → Mat) (d : ℝ) : Prop :=
  ∃ v : Vec, ∀ u : ℤ → Vec, Orbit h 0 M u → u 0 = v → ∀ n : ℕ, d^n ≤ ‖u n‖

theorem Grid.compare (G : Grid h M N) (hn : SL N) (hexp : Expands h M d)
    (hD : 1 ≤ D) (hstep : ∀ x : ℝ, ∀ v : Vec, ‖(N x)⁻¹ *ᵥ v‖ ≤ D * ‖v‖) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, d^n ≤ K * D^⌊n*h⌋₊ := by
  obtain ⟨v,hv⟩ := hexp
  let w := G.down 0 v
  have hw := G.down_orbit 0 v
  let u := G.up 0 (w 0)
  have hu : u 0 = v := by
    simp only [u,up,zpow_zero,one_smul,Int.cast_zero,zero_mul,add_zero]
    simpa [w] using G.down_eq 0 v 0
  obtain ⟨C,hc⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    G.cont.continuousOn
  have hc₀ : 0 ≤ C := (norm_nonneg _).trans (hc 0 ⟨le_rfl,zero_le_one⟩)
  refine ⟨2*C*‖w 0‖+1,by positivity,fun n => ?_⟩
  let m := ⌊n*h⌋₊
  let y := (0 : ℝ) + (n : ℤ)*h + (-(m : ℤ) : ℤ)
  have hy : y ∈ Icc (0 : ℝ) 1 := by
    have h₀ := mul_nonneg (Nat.cast_nonneg n) G.positive.le
    simp only [y,m,Int.cast_natCast,Int.cast_neg,zero_add,mem_Icc]
    constructor <;> linarith [Nat.floor_le h₀,Nat.lt_floor_add_one ((n:ℝ)*h)]
  have hb : ‖u n‖ = ‖G.A y *ᵥ w (-(m : ℤ))‖ := by
    dsimp only [u]
    rw [G.lattice hw n (-(m : ℤ)),norm_smul,norm_zpow,G.norm_sign,_root_.one_zpow,one_mul]
  apply (hv u (G.up_orbit 0 (w 0)) hu n).trans
  rw [hb]
  refine (action_bound _ _).trans ?_
  have hD₀ := zero_le_one.trans hD
  have hw' : ‖w (-(m : ℤ))‖ ≤ D^m * ‖w 0‖ := hw.past_bound hn hD hstep m
  calc
    _ ≤ 2 * C * (D^m * ‖w 0‖) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hc _ hy) (by norm_num)) hw'
        (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      change _ ≤ (2*C*‖w 0‖+1)*D^m
      linarith [pow_nonneg hD₀ m]

theorem Grid.rate (G : Grid h M N) (hn : SL N) (hexp : Expands h M d)
    (hd : 0 < d) (hD : 1 ≤ D)
    (hstep : ∀ x : ℝ, ∀ v : Vec, ‖(N x)⁻¹ *ᵥ v‖ ≤ D * ‖v‖) :
    Real.log d ≤ h * Real.log D := by
  obtain ⟨K,hK,hc⟩ := G.compare hn hexp hD hstep
  have hD' := zero_lt_one.trans_le hD
  by_contra! hsmall
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.log K / (Real.log d - h * Real.log D))
  rw [div_lt_iff₀ (sub_pos.mpr hsmall)] at hn
  have he := Real.log_le_log (pow_pos hd _) (hc n)
  rw [Real.log_pow,Real.log_mul hK.ne' (pow_pos hD' _).ne',Real.log_pow] at he
  have hfloor := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) G.positive.le)
  linarith [mul_le_mul_of_nonneg_right hfloor (Real.log_nonneg hD)]

open RealUpper Harper in
theorem harper_expands {E : ℝ} (he : 5 ≤ |E|) (h : ℝ) :
    Expands h (raw E (-1) 0) 2 := by
  refine ⟨![1,0],fun u hu h₀ n => ?_⟩
  have cone (m : ℕ) : 2^m ≤ ‖u m 0‖ ∧ ‖u m 1‖ ≤ ‖u m 0‖ := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      have hv : ‖V h 0 m‖ ≤ 2 := by
        rw [V,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
      have hl : 3 ≤ ‖(E : ℂ) - V h 0 m‖ := by
        have := norm_sub_norm_le (E : ℂ) (V h 0 m)
        rw [Complex.norm_real,Real.norm_eq_abs] at this
        linarith
      have hf : 2 * ‖u m 0‖ ≤ ‖((E : ℂ) - V h 0 m) * u m 0 - u m 1‖ := by
        have hc := norm_sub_norm_le (((E : ℂ) - V h 0 m) * u m 0) (u m 1)
        rw [norm_mul] at hc
        linarith [mul_le_mul_of_nonneg_right hl (norm_nonneg (u m 0)),ih.2]
      rw [Nat.cast_succ,hu,harper_raw,pow_succ']
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,← sub_eq_add_neg]
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by norm_num : (0:ℝ) ≤ 2)).trans hf,
        (show ‖u m 0‖ ≤ 2 * ‖u m 0‖ by linarith [norm_nonneg (u m 0)]).trans hf⟩
  exact (cone n).1.trans (norm_le_pi_norm _ _)

end CriticalAMO.Monodromy
