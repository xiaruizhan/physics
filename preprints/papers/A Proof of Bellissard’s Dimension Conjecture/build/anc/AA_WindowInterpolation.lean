module

public import AA_WindowBlock

/-! # Recovering all three Laurent coefficients at a uniform cost -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.WindowAnchors
open Matrix HalfShift.Chart
open Tangent (Mat c0 p0 q0)
open CriticalAMO.Frame (transfer)
open scoped Matrix.Norms.Elementwise Real

variable {T U V : ℂ} {A P Q B X Y Z : Mat}

def slope (T U : ℂ) (X Y : Mat) := (U-T)⁻¹ • (X-Y)
def plus (T U V : ℂ) (X Y Z : Mat) :=
  (U-V)⁻¹ • (U • slope T U X Y - V • slope T V X Z)
def minus (T U : ℂ) (X Y P : Mat) := (T*U) • (P - slope T U X Y)
def middle (T : ℂ) (X P Q : Mat) := X + T • P + T⁻¹ • Q

def eval (A P Q : Mat) (T : ℂ) := A - T • P - T⁻¹ • Q

theorem slope_eq (hT : T ≠ 0) (hU : U ≠ 0) (hu : U-T ≠ 0) :
    slope T U (eval A P Q T) (eval A P Q U) = P - (T*U)⁻¹ • Q := by
  ext i j
  simp only [slope,eval,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  field_simp
  ring

theorem interpolate (hT : T ≠ 0) (hU : U ≠ 0) (hV : V ≠ 0)
    (hu : U-T ≠ 0) (hv : V-T ≠ 0) (hw : U-V ≠ 0)
    (hx : X = eval A P Q T) (hy : Y = eval A P Q U) (hz : Z = eval A P Q V) :
    plus T U V X Y Z = P ∧ minus T U X Y P = Q ∧ middle T X P Q = A := by
  subst X Y Z
  refine ⟨?_,?_,?_⟩
  · rw [plus,slope_eq hT hU hu,slope_eq hT hV hv]
    ext i j
    simp only [Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
    field_simp
    ring
  · rw [minus,slope_eq hT hU hu,sub_sub_cancel,smul_inv_smul₀ (mul_ne_zero hT hU)]
  · rw [middle,eval]
    abel

theorem sample_change {E s t : ℂ} (hb : B.det ≠ 0)
    (he : X * B = B * (transfer E s t T)ᵀ) :
    Xᵀ = eval (Normal.change Bᵀ (c0 E s t)) (Normal.change Bᵀ (p0 t))
      (Normal.change Bᵀ (q0 t)) T := by
  have h : Normal.change Bᵀ (transfer E s t T) = Xᵀ :=
    (Normal.change_eq (by simpa using hb : Bᵀ.det ≠ 0)).mpr
      (by simpa only [transpose_mul,transpose_transpose] using
        congrArg Matrix.transpose he.symm)
  rw [← h]
  simp only [Normal.change,transfer,eval,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]

structure Nodes (T U V : ℂ) : Prop where
  top : ‖T‖ = 1
  mid : ‖U‖ = Real.exp (-π)
  bot : ‖V‖ = Real.exp (-(2*π))

def gapCost := (1 - Real.exp (-π))⁻¹ + (1 - Real.exp (-(2*π)))⁻¹ +
  (Real.exp (-π) - Real.exp (-(2*π)))⁻¹

namespace Nodes
variable (n : Nodes T U V)
include n

theorem small : ‖U‖ ≤ 1 ∧ ‖V‖ ≤ 1 := by
  rw [n.mid,n.bot]
  constructor <;> exact Real.exp_le_one_iff.mpr (by linarith [Real.pi_pos])

theorem nonzero : T ≠ 0 ∧ U ≠ 0 ∧ V ≠ 0 :=
  ⟨norm_ne_zero_iff.mp (n.top.trans_ne one_ne_zero),
    norm_ne_zero_iff.mp (n.mid.trans_ne (Real.exp_pos _).ne'),
    norm_ne_zero_iff.mp (n.bot.trans_ne (Real.exp_pos _).ne')⟩

omit n in
private theorem gap {x y : ℂ} {d : ℝ} (h : d = ‖x‖-‖y‖) (hp : 0 < d) :
    x-y ≠ 0 ∧ ‖(x-y)⁻¹‖ ≤ d⁻¹ := by
  have hn : d ≤ ‖x-y‖ := h.trans_le (norm_sub_norm_le _ _)
  refine ⟨norm_pos_iff.mp (hp.trans_le hn),?_⟩
  simpa [one_div] using one_div_le_one_div_of_le hp hn

theorem gaps : (U-T ≠ 0 ∧ ‖(U-T)⁻¹‖ ≤ gapCost) ∧
    (V-T ≠ 0 ∧ ‖(V-T)⁻¹‖ ≤ gapCost) ∧ (U-V ≠ 0 ∧ ‖(U-V)⁻¹‖ ≤ gapCost) := by
  have h₁ : 0 < 1 - Real.exp (-π) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h₂ : 0 < 1 - Real.exp (-(2*π)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have h₃ : 0 < Real.exp (-π) - Real.exp (-(2*π)) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [Real.pi_pos]))
  obtain ⟨ha,ha'⟩ := gap (x := T) (y := U) (by rw [n.top,n.mid]) h₁
  obtain ⟨hb,hb'⟩ := gap (x := T) (y := V) (by rw [n.top,n.bot]) h₂
  obtain ⟨hc,hc'⟩ := gap (x := U) (y := V) (by rw [n.mid,n.bot]) h₃
  rw [← neg_sub T U,← neg_sub T V,inv_neg,inv_neg,norm_neg,norm_neg]
  refine ⟨⟨neg_ne_zero.mpr ha,ha'.trans ?_⟩,⟨neg_ne_zero.mpr hb,hb'.trans ?_⟩,
    hc,hc'.trans ?_⟩
  all_goals unfold gapCost; linarith [inv_pos.mpr h₁,inv_pos.mpr h₂,inv_pos.mpr h₃]

end Nodes

def slopeCost (C : ℝ) := C+C+2+gapCost
def plusCost (C : ℝ) := (slopeCost C+1)+(slopeCost C+1)+2+gapCost
def minusCost (C : ℝ) := plusCost C+slopeCost C+2+1
def middleCost (C : ℝ) := C+(plusCost C+1)+2+(minusCost C+1)+2
def coefficientCost (C : ℝ) := max (middleCost C) (max (plusCost C) (minusCost C))

variable {h C : ℝ} {S : Set Params} {R₀ R₁ R₂ : Params → Mat}

def high (T U V : ℂ) (R₀ R₁ R₂ : Params → Mat) (p : Params) :=
  plus T U V (R₀ p)ᵀ (R₁ p)ᵀ (R₂ p)ᵀ
def low (T U V : ℂ) (R₀ R₁ R₂ : Params → Mat) (p : Params) :=
  minus T U (R₀ p)ᵀ (R₁ p)ᵀ (high T U V R₀ R₁ R₂ p)
def center (T U V : ℂ) (R₀ R₁ R₂ : Params → Mat) (p : Params) :=
  middle T (R₀ p)ᵀ (high T U V R₀ R₁ R₂ p) (low T U V R₀ R₁ R₂ p)

theorem Nodes.coefficients (n : Nodes T U V)
    (h₀ : Bound h C S R₀) (h₁ : Bound h C S R₁) (h₂ : Bound h C S R₂) :
    Bound h (coefficientCost C) S (center T U V R₀ R₁ R₂) ∧
    Bound h (coefficientCost C) S (high T U V R₀ R₁ R₂) ∧
    Bound h (coefficientCost C) S (low T U V R₀ R₁ R₂) := by
  obtain ⟨⟨-,ha⟩,⟨-,hb⟩,-,hc⟩ := n.gaps
  have d₁ := (h₀.transpose.sub h₁.transpose).smul _ ha
  have d₂ := (h₀.transpose.sub h₂.transpose).smul _ hb
  have hp : Bound h (plusCost C) S (high T U V R₀ R₁ R₂) :=
    ((d₁.smul _ n.small.1).sub (d₂.smul _ n.small.2)).smul _ hc
  have hu : ‖T*U‖ ≤ 1 := by rw [norm_mul,n.top,one_mul]; exact n.small.1
  have hq : Bound h (minusCost C) S (low T U V R₀ R₁ R₂) := (hp.sub d₁).smul _ hu
  have hT : ‖T⁻¹‖ ≤ 1 := by simp [n.top]
  have hm : Bound h (middleCost C) S (center T U V R₀ R₁ R₂) :=
    (h₀.transpose.add (hp.smul T n.top.le)).add (hq.smul _ hT)
  exact ⟨hm.mono (le_max_left _ _),hp.mono ((le_max_left _ _).trans (le_max_right _ _)),
    hq.mono ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Nodes.real_coefficients (n : Nodes T U V) {p : Params}
    {E s t : ℂ} (hb : B.det ≠ 0)
    (h₀ : R₀ p * B = B * (transfer E s t T)ᵀ)
    (h₁ : R₁ p * B = B * (transfer E s t U)ᵀ)
    (h₂ : R₂ p * B = B * (transfer E s t V)ᵀ) :
    center T U V R₀ R₁ R₂ p = Normal.change Bᵀ (c0 E s t) ∧
    high T U V R₀ R₁ R₂ p = Normal.change Bᵀ (p0 t) ∧
    low T U V R₀ R₁ R₂ p = Normal.change Bᵀ (q0 t) := by
  obtain ⟨ht,hu,hv⟩ := n.nonzero
  obtain ⟨⟨ha,-⟩,⟨hd,-⟩,he,-⟩ := n.gaps
  obtain ⟨hP,hQ,hA⟩ := interpolate ht hu hv ha hd he
    (sample_change hb h₀) (sample_change hb h₁) (sample_change hb h₂)
  simp only [center,low,high,hP,hQ,hA,and_self]

end CriticalAMO.Monodromy.WindowAnchors
