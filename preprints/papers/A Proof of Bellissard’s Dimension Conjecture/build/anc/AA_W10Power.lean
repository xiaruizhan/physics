module

public import AA_WindingRotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # W10: frozen powers with a fixed, not just modular, argument -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Frozen
open Set Matrix Real
open Tangent (Mat)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {X : Lift}

private theorem lin_re {A : Mat} (h : IsReal A) :
    2 * ((lin A).re : ℂ) = A 0 0 + A 1 1 := by
  apply Complex.ext <;> simp [lin,h.im]
  ring

private theorem cayley (A B : Mat) (hd : A.det = 1) :
    lin (A*(A*B)) = (A 0 0 + A 1 1)*lin (A*B) - lin B := by
  rw [det_fin_two] at hd
  have he : A*(A*B) = (A 0 0 + A 1 1) • (A*B) - B := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination -B 0 0 * hd
            | linear_combination -B 0 1 * hd
            | linear_combination -B 1 0 * hd
            | linear_combination -B 1 1 * hd
  rw [he]
  simp [lin]
  ring

theorem lin_rec (hd : X.A.det = 1) (n : ℕ) :
    lin (X^(n+2)).A = 2*((lin X.A).re:ℂ)*lin (X^(n+1)).A - lin (X^n).A := by
  rw [lin_re X.direct.real,pow_succ',pow_succ',Lift.mul_A,Lift.mul_A]
  exact cayley _ _ hd

def u (X : Lift) (n : ℕ) := (lin (X^n).A).re
def v (X : Lift) (n : ℕ) := (lin (X^n).A).im

theorem u_rec (hd : X.A.det = 1) (n : ℕ) :
    u X (n+2) = 2*(lin X.A).re*u X (n+1) - u X n := by
  simp [u,lin_rec hd]

theorem v_rec (hd : X.A.det = 1) (n : ℕ) :
    v X (n+2) = 2*(lin X.A).re*v X (n+1) - v X n := by
  simp [v,lin_rec hd]

theorem hyperbolic (hd : X.A.det = 1) (hx : 1 ≤ (lin X.A).re) (n : ℕ) :
    1 ≤ u X n ∧ u X n ≤ u X (n+1) := by
  induction n with
  | zero => simpa [u] using hx
  | succ n ih =>
    refine ⟨ih.1.trans ih.2,?_⟩
    rw [u_rec hd]
    have hp : 0 ≤ u X (n+1) := zero_le_one.trans (ih.1.trans ih.2)
    linarith only [ih.2,mul_le_mul_of_nonneg_right hx hp]

private theorem sum_angles (θ : ℝ) (n : ℕ) :
    cos (((n:ℝ)+2)*θ) + cos ((n:ℝ)*θ) = 2*cos (((n:ℝ)+1)*θ)*cos θ ∧
    sin (((n:ℝ)+2)*θ) + sin ((n:ℝ)*θ) = 2*sin (((n:ℝ)+1)*θ)*cos θ := by
  rw [cos_add_cos,sin_add_sin,show (((n:ℝ)+2)*θ+n*θ)/2 = (n+1)*θ by ring,
    show (((n:ℝ)+2)*θ-n*θ)/2 = θ by ring]
  exact ⟨rfl,rfl⟩

theorem elliptic {θ : ℝ} (hd : X.A.det = 1) (ht : cos θ = (lin X.A).re) (n : ℕ) :
    u X n = cos ((n:ℝ)*θ) ∧ v X n * sin θ = (lin X.A).im * sin ((n:ℝ)*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [u,v]
  | one => simp [u,v,ht]
  | more n hn hs =>
    rw [u_rec hd,v_rec hd,← ht]
    push_cast at hn hs ⊢
    constructor
    · rw [hs.1,hn.1]; linarith only [(sum_angles θ n).1]
    · rw [sub_mul,mul_assoc (2 * cos θ),hs.2,hn.2]
      linarith only [congrArg (fun z => (lin X.A).im*z) (sum_angles θ n).2]

theorem half_plane (hd : X.A.det = 1) (hx : 0 < (lin X.A).re) (hy : (lin X.A).im < 0)
    (n : ℕ) : 0 < cos ((X^n).l.im + n * arccos (lin X.A).re) := by
  let θ := arccos (lin X.A).re
  have h : 0 < u X n*cos (n*θ) - v X n*sin (n*θ) := by
    rcases le_or_gt 1 (lin X.A).re with hc|hc
    · rw [show θ = 0 from arccos_of_one_le hc]
      simpa using zero_lt_one.trans_le (hyperbolic hd hc n).1
    have hcos : cos θ = (lin X.A).re := cos_arccos (by linarith) hc.le
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi (arccos_pos.mpr hc)
      (arccos_lt_pi.mpr (by linarith))
    obtain ⟨hu,hv⟩ := elliptic hd hcos n
    rw [hu]
    apply pos_of_mul_pos_left _ hs.le
    rw [sub_mul,mul_right_comm (v X n),hv]
    have h₁ := sin_sq_add_cos_sq ((n:ℝ)*θ)
    rcases eq_or_ne (sin ((n:ℝ)*θ)) 0 with ht|ht
    · rw [ht] at h₁ ⊢
      rw [← sq, show cos ((n:ℝ)*θ)^2 = 1 by linarith]
      simpa using hs
    rw [mul_assoc (lin X.A).im,← sq (sin _),← sq (cos _)]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos hy (sq_pos_of_ne_zero ht)).trans_le
      (mul_nonneg (sq_nonneg _) hs.le))
  unfold u v at h
  rw [← (X^n).exp_l,Complex.exp_re,Complex.exp_im,mul_assoc,mul_assoc,← mul_sub,← cos_add] at h
  exact pos_of_mul_pos_right h (Real.exp_pos _).le

private theorem select {t : ℝ} (ht : |t| < 3*π/2) (hc : 0 < cos t) : |t| < π/2 := by
  by_contra! hn
  have h := cos_nonpos_of_pi_div_two_le_of_le hn (by linarith)
  rw [cos_abs] at h
  exact hc.not_ge h

theorem power_bound (hd : X.A.det = 1) (hx : 0 < (lin X.A).re) (hy : (lin X.A).im < 0)
    (ha : X.l.im ∈ Ioc (-(π/2)) 0) (n : ℕ) :
    |(X^n).l.im + n * arccos (lin X.A).re| < π/2 := by
  have h₀ : |X.l.im + arccos (lin X.A).re| < π/2 :=
    abs_lt.mpr ⟨by linarith [ha.1,arccos_nonneg (lin X.A).re],
      by linarith [ha.2,arccos_lt_pi_div_two.mpr hx]⟩
  induction n with
  | zero => simp [pi_pos]
  | succ n ih =>
    apply select _ (half_plane hd hx hy _)
    rw [pow_succ,Nat.cast_succ]
    obtain ⟨h₁,h₂⟩ := abs_lt.mp (Lift.bound (X^n) X)
    obtain ⟨h₃,h₄⟩ := abs_lt.mp ih
    obtain ⟨h₅,h₆⟩ := abs_lt.mp h₀
    exact abs_lt.mpr (by constructor <;> linarith)

end CriticalAMO.RealWinding.Frozen
