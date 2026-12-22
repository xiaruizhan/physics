module

public import AA_Tangent
public import Mathlib.Analysis.Complex.Liouville

/-! # Circle comparison at the two ends of a monodromy frame

We work on each circle separately. No Laurent expansion, irrationality or
nonresonance is needed for the off-diagonal argument.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open Tangent Matrix Metric

variable {ρ z : ℂ} {K : ℂ → Mat} {d : ℂ → Fin 2 → ℂ}

theorem zero_of_strict_step {f : ℂ → ℂ} (hρ : ‖ρ‖ = 1)
    (hf : ContinuousOn f (sphere 0 ‖z‖))
    (hstep : ∀ w, ‖w‖ = ‖z‖ → f w ≠ 0 → ‖f w‖ < ‖f (ρ*w)‖) :
    f z = 0 := by
  have hz : z ∈ sphere (0:ℂ) ‖z‖ := by simp
  obtain ⟨w,hw,hm⟩ := (isCompact_sphere 0 ‖z‖).exists_isMaxOn ⟨_,hz⟩ hf.norm
  have hw' : ‖w‖ = ‖z‖ := by simpa [mem_sphere] using hw
  by_contra h
  have hp : 0 < ‖f w‖ := (norm_pos_iff.mpr h).trans_le (hm hz)
  exact (not_lt_of_ge (hm (show ρ*w ∈ sphere (0:ℂ) ‖z‖ by
    simp [hρ,hw'])) (hstep w hw' (norm_pos_iff.mp hp)))

private theorem strict_factor {a b u v : ℂ} (hab : ‖a‖ < ‖b‖)
    (hu : u ≠ 0) (he : a * v = u * b) : ‖u‖ < ‖v‖ := by
  have h := congrArg norm he
  simp only [norm_mul] at h
  by_contra! hv
  have hc := mul_lt_mul_of_pos_right hab (norm_pos_iff.mpr hu)
  rw [mul_comm ‖b‖, ← h] at hc
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hc

/-- The expression covers both a comparison of two frames and the
logarithmic derivative of a frame with stationary output. -/
theorem vanishing (hρ : ‖ρ‖ = 1)
    (hc : ∀ i j, ContinuousOn (fun w => K w i j) (sphere 0 ‖z‖))
    (hs : ∀ w, ‖w‖ = ‖z‖ → ‖d w 0‖ < ‖d w 1‖)
    (he : ∀ w, ‖w‖ = ‖z‖ → diagonal (d w) * K (ρ*w) = K w * diagonal (d w)) :
    K z 0 1 = 0 ∧ K z 1 0 = 0 := by
  have hne : ρ ≠ 0 := norm_ne_zero_iff.mp (hρ ▸ one_ne_zero)
  constructor
  · apply zero_of_strict_step hρ (hc 0 1)
    intro w hw hw'
    apply strict_factor (hs w hw) hw'
    simpa only [diagonal_mul,mul_diagonal] using congrArg (fun A : Mat => A 0 1) (he w hw)
  · apply zero_of_strict_step (show ‖ρ⁻¹‖ = 1 by simp [hρ]) (hc 1 0)
    intro w hw hw'
    have hh : ‖ρ⁻¹*w‖ = ‖z‖ := by simp [hρ,hw]
    apply strict_factor (hs _ hh) hw'
    have hh' := congrArg (fun A : Mat => A 1 0) (he _ hh)
    simp only [diagonal_mul,mul_diagonal,mul_inv_cancel_left₀ hne] at hh'
    exact (mul_comm _ _).trans (hh'.symm.trans (mul_comm _ _))

theorem commutes (hρ : ‖ρ‖ = 1)
    (hc : ∀ i j, ContinuousOn (fun w => K w i j) (sphere 0 ‖z‖))
    (hs : ∀ w, ‖w‖ = ‖z‖ → ‖d w 0‖ < ‖d w 1‖)
    (he : ∀ w, ‖w‖ = ‖z‖ → diagonal (d w) * K (ρ*w) = K w * diagonal (d w))
    (g : Fin 2 → ℂ) :
    diagonal g * K z = K z * diagonal g := by
  obtain ⟨h₀,h₁⟩ := vanishing hρ hc hs he
  ext i j
  rw [diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,mul_comm]

open Set Bornology

/-- End comparison data. The large diagonal Gaussian and its inverse
are not assumed bounded. The outer two holomorphic factors are written
in the input coordinate x; K is in the output coordinate t. -/
structure Cap (C : ℂ → Mat) (U : Set ℂ) where
  x : ℂ → ℂ
  t : ℂ → ℂ
  F : ℂ → Mat
  L : ℂ → Mat
  K : ℂ → Mat
  g : ℂ → Fin 2 → ℂ
  gi : ℂ → Fin 2 → ℂ
  d : ℂ → Fin 2 → ℂ
  ρ : ℂ
  R : ℝ
  S : ℝ
  rotation : ‖ρ‖ = 1
  xr : ∀ z ∈ U, ‖x z‖ ≤ R
  tr : ∀ z ∈ U, ‖t z‖ ≤ S
  tn : ∀ z ∈ U, t z ≠ 0
  contF : ∀ i j, ContinuousOn (fun w => F w i j) (closedBall 0 R)
  contL : ∀ i j, ContinuousOn (fun w => L w i j) (closedBall 0 R)
  contK : ∀ i j, ContinuousOn (fun w => K w i j) (closedBall 0 S)
  sep : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ S → ‖d w 0‖ < ‖d w 1‖
  twist : ∀ w : ℂ, w ≠ 0 → ‖w‖ ≤ S →
    diagonal (d w) * K (ρ*w) = K w * diagonal (d w)
  cancel : ∀ z ∈ U, diagonal (g z) * diagonal (gi z) = (1 : Mat)
  factor : ∀ z ∈ U, C z =
    F (x z) * (diagonal (g z) * K (t z) * diagonal (gi z)) * L (x z)

variable {C : ℂ → Mat} {U : Set ℂ}

theorem Cap.reduced (a : Cap C U) (hz : z ∈ U) :
    C z = a.F (a.x z) * a.K (a.t z) * a.L (a.x z) := by
  have hr {w : ℂ} (h : ‖w‖ = ‖a.t z‖) : w ≠ 0 ∧ ‖w‖ ≤ a.S :=
    ⟨norm_ne_zero_iff.mp (h.symm ▸ norm_ne_zero_iff.mpr (a.tn z hz)),
      h.le.trans (a.tr z hz)⟩
  have hc := commutes (K := a.K) (z := a.t z) (d := a.d) a.rotation
    (fun i j => (a.contK i j).mono (fun w hw => by
      simp only [mem_closedBall,dist_zero_right]
      exact (hr (by simpa [mem_sphere] using hw)).2))
    (fun w hw => a.sep _ (hr hw).1 (hr hw).2)
    (fun w hw => a.twist _ (hr hw).1 (hr hw).2) (a.g z)
  rw [a.factor z hz, hc, mul_assoc (a.K _), a.cancel z hz, mul_one]

theorem Cap.bounded (a : Cap C U) (i j : Fin 2) :
    IsBounded ((fun z => C z i j) '' U) := by
  let V : Set (ℂ × ℂ) := closedBall 0 a.R ×ˢ closedBall 0 a.S
  let f (v : ℂ × ℂ) := (a.F v.1 * a.K v.2 * a.L v.1) i j
  have hf : ContinuousOn f V := by
    simp only [f, Matrix.mul_apply]
    refine continuousOn_finsetSum _ fun k _ => ContinuousOn.mul ?_
      ((a.contL k j).comp continuous_fst.continuousOn fun _ h => h.1)
    refine continuousOn_finsetSum _ fun l _ => ContinuousOn.mul
      ((a.contF i l).comp continuous_fst.continuousOn fun _ h => h.1)
      ((a.contK l k).comp continuous_snd.continuousOn fun _ h => h.2)
  have hv : IsCompact V := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  refine (hv.image_of_continuousOn hf).isBounded.subset ?_
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨(a.x z,a.t z),⟨?_,?_⟩,?_⟩
  · simpa only [mem_closedBall, dist_zero_right] using a.xr z hz
  · simpa only [mem_closedBall, dist_zero_right] using a.tr z hz
  · simp only [f, a.reduced hz]

private theorem in_window (z : ℂ) (R : ℝ) (hz : |z.im| ≤ R) :
    z - (⌊z.re⌋ : ℂ) * 1 ∈ closedBall 0 (1+R) := by
  simp only [mem_closedBall, dist_zero_right, mul_one]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,Complex.intCast_re,Complex.intCast_im,sub_zero]
  exact add_le_add (abs_le.mpr ⟨by linarith [Int.floor_le z.re],
    by linarith [Int.lt_floor_add_one z.re]⟩) hz

/-- Two compatible caps and periodicity force the entire comparison to be
constant. Here the two caps need not have the same radii or coordinates. -/
theorem constant_of_caps {R : ℝ} (hp : Function.Periodic C 1)
    (hd : ∀ i j, Differentiable ℂ (fun z => C z i j))
    (top : Cap C {z | R ≤ z.im}) (bot : Cap C {z | z.im ≤ -R})
    (z w : ℂ) : C z = C w := by
  ext i j
  refine (hd i j).apply_eq_apply_of_bounded ?_ _ _
  have hc := ((isCompact_closedBall (0 : ℂ) (1+R)).image (hd i j).continuous).isBounded
  refine ((top.bounded i j).union ((bot.bounded i j).union hc)).subset ?_
  rintro _ ⟨u,rfl⟩
  by_cases ht : R ≤ u.im
  · exact .inl ⟨u,ht,rfl⟩
  by_cases hb : u.im ≤ -R
  · exact .inr (.inl ⟨u,hb,rfl⟩)
  refine .inr (.inr ⟨_, in_window u R (abs_le.mpr ⟨(not_le.mp hb).le,
    (not_le.mp ht).le⟩), ?_⟩)
  exact congrArg (fun A : Mat => A i j) (hp.sub_int_mul_eq (x := u) ⌊u.re⌋)

/-- A cancellation form for the two end factorizations: if
D Φ(ρt) = Φ(t) N(t), D Ψ(ρt) = Ψ(t) N(t) then K = Φ Ψ⁻¹ has the
twisted relation used by the circle comparison. -/
theorem twist_of_output {Φ Ψ J N D : ℂ → Mat}
    (ha : D z * Φ (ρ*z) = Φ z * N z)
    (hb : D z * Ψ (ρ*z) = Ψ z * N z)
    (hr : Ψ (ρ*z) * J (ρ*z) = 1)
    (hl : J z * Ψ z = 1) :
    D z * (Φ (ρ*z) * J (ρ*z)) = (Φ z * J z) * D z := by
  have h : N z * J (ρ*z) = J z * D z := by
    calc
      _ = J z * (Ψ z * N z) * J (ρ*z) := by rw [← mul_assoc,hl,one_mul]
      _ = _ := by rw [← hb,mul_assoc,mul_assoc,hr,mul_one]
  rw [← mul_assoc,ha,mul_assoc,h,mul_assoc]

private theorem right_cancel {A B P Q : Mat} (he : A * P = B * P)
    (hi : P * Q = 1) : A = B := by
  have h := congrArg (fun M => M * Q) he
  simpa only [mul_assoc,hi,mul_one] using h

/-- Global comparison, requiring only a common choice of charts.
A = C B are two invertible frames with the same output P. The two
input matrices are conjugate by the *single* matrix C(0). -/
theorem compare_inputs {R : ℝ} {h : ℂ} {A B J P M N : ℂ → Mat}
    (hB : ∀ z, B z * J z = 1)
    (hC : ∀ z, A z = C z * B z)
    (hA₁ : ∀ z, A (z+1) = A z * P z)
    (hB₁ : ∀ z, B (z+1) = B z * P z)
    (hA₂ : ∀ z, A (z+h) = M z * A z)
    (hB₂ : ∀ z, B (z+h) = N z * B z)
    (hd : ∀ i j, Differentiable ℂ (fun z => C z i j))
    (top : Cap C {z | R ≤ z.im}) (bot : Cap C {z | z.im ≤ -R}) :
    ∀ z, M z * C 0 = C 0 * N z := by
  have hp : Function.Periodic C 1 := by
    intro z
    apply right_cancel _ (hB (z+1))
    rw [← hC,hA₁,hC z,hB₁,mul_assoc]
  have hc := fun z => constant_of_caps hp hd top bot z 0
  intro z
  apply right_cancel _ (hB z)
  rw [mul_assoc,← hc z,← hC,← hA₂,hC (z+h),hB₂,hc (z+h),hc z,mul_assoc]

end CriticalAMO.Frame
