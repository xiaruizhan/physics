module

public import AA_WronskianSum
public import AA_SmallDivisor
public import AA_Chambers
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.LinearCombination

/-! # Counting visits at either of two rational scales (Q5) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Finset Chambers
open scoped Real

variable {P Q : ℕ} {r h : ℝ}

structure Approx (h : ℝ) (Q : ℕ) : Prop where
  pos : 0 < Q
  num : ∃ P : ℕ, P.Coprime Q ∧ |h*Q-P| ≤ 1/(Q:ℝ)

theorem grid_inj (hp : P.Coprime Q) (m : ℕ → ℤ) :
    Set.InjOn (fun i : ℕ => (P:ℤ) * i - Q * m i) (↑(range Q)) := by
  intro i hi j hj e
  have hm : P*i ≡ P*j [MOD Q] := by
    rw [← Int.natCast_modEq_iff,Int.modEq_iff_dvd]
    push_cast
    refine ⟨m j - m i,?_⟩
    dsimp at e
    linear_combination -e
  exact (Nat.ModEq.cancel_left_of_coprime hp.symm hm).eq_of_lt_of_lt
    (mem_range.mp hi) (mem_range.mp hj)

theorem integer_count (a b : ℝ) (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b-a+1 := by
  rw [Int.card_Icc]
  by_cases hx : 0 ≤ ⌊b⌋ + 1 - ⌈a⌉
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hx]
    push_cast
    linarith [Int.floor_le b, Int.le_ceil a]
  rw [Int.toNat_of_nonpos (le_of_not_ge hx),Nat.cast_zero]
  linarith

theorem Approx.visits (a : Approx h Q) (hr : 0 ≤ r) (t : ℝ)
    (f : ℕ → ℝ) (hf : ∀ i, f i ≤ r → |h*i+t-round (h*i+t)| ≤ r) :
    (∑ i ∈ range Q, if f i ≤ r then (1:ℝ) else 0) ≤ 4 + 2*r*Q := by
  obtain ⟨P,hp,hp'⟩ := a.num
  have hq := a.pos
  let m (i : ℕ) := round (h*i+t)
  let g (i : ℕ) := (P:ℤ)*i-Q*m i
  let a₀ := -t*Q - (1+r*Q)
  let b₀ := -t*Q + (1+r*Q)
  let I := (range Q).filter fun i => f i ≤ r
  have hsub : Set.MapsTo g (↑I) (↑(Icc ⌈a₀⌉ ⌊b₀⌋)) := by
    intro i hi
    obtain ⟨hi,hf'⟩ := mem_filter.mp hi
    have h₁ : |(h*Q-P)*i| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      have hx : (i:ℝ) ≤ Q := by exact_mod_cast (mem_range.mp hi).le
      exact (mul_le_mul hp' hx (Nat.cast_nonneg _) (by positivity)).trans_eq
        (one_div_mul_cancel (by positivity))
    have h₂ : |(h*i+t-m i)*Q| ≤ r*Q := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
      exact mul_le_mul_of_nonneg_right (hf i hf') (Nat.cast_nonneg _)
    rw [abs_le] at h₁ h₂
    rw [mem_coe, mem_Icc, Int.ceil_le, Int.le_floor]
    unfold g a₀ b₀
    push_cast
    constructor <;> linarith
  have hinj := (grid_inj hp m).mono (show (↑I : Set ℕ) ⊆ ↑(range Q)
    from fun i hi => (mem_filter.mp hi).1)
  have hle : (I.card:ℝ) ≤ (Icc ⌈a₀⌉ ⌊b₀⌋).card :=
    by exact_mod_cast card_le_card_of_injOn g hsub hinj
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one]
  apply (hle.trans (integer_count a₀ b₀ (by unfold a₀ b₀; nlinarith))).trans
  unfold a₀ b₀
  linarith

theorem Approx.chord_visits (a : Approx h Q) (hr : 0 ≤ r)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) :
    (∑ i ∈ range Q, if ‖(root h)^i*z-w‖ ≤ r then (1:ℝ) else 0) ≤ 4 + 2*r*Q := by
  let t := Complex.arg (z/w)/(2*π)
  have ht : root t = z/w := by
    have ht₀ : 2*π*t = Complex.arg (z/w) := mul_div_cancel₀ _ (by positivity)
    rw [root, ht₀, Circle.coe_exp]
    simpa [norm_div,hz,hw] using Complex.norm_mul_exp_arg_mul_I (z/w)
  apply a.visits hr t (fun i => ‖(root h)^i*z-w‖)
  intro i hi
  have he : root (h*i+t) = root h ^ i * root t := by
    simp only [root,show 2*π*(h*i+t) = i * (2*π*h) + 2*π*t by ring,
      Circle.exp_add,Circle.exp_natCast_mul,Circle.coe_mul,Circle.coe_pow]
  have hn : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hw]; norm_num)
  have hu : ‖1-root (h*i+t)‖ ≤ r := by
    rw [he,ht,← mul_div_assoc, ← div_self hn, ← sub_div, norm_div,hw,div_one,norm_sub_rev]
    exact hi
  have hl : 4 * |h*i+t-round (h*i+t)| ≤ ‖1-root (h*i+t)‖ := by
    simpa [root] using Gauss.chord_lower (h*i+t) 1
  linarith

variable {ι : Type*} {S : Equiv.Perm ι} {z w : ι → ℂ}

structure Orbit (S : Equiv.Perm ι) (h : ℝ) (z : ι → ℂ) : Prop where
  unit : ∀ i, ‖z i‖ = 1
  step : ∀ i, z (S i) = root h * z i

def chord (z w : ι → ℂ) (i j : ι) := ‖z i - w j‖

theorem Orbit.pow (a : Orbit S h z) (i : ι) (n : ℕ) :
    z ((S^n) i) = root h ^ n * z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply,a.step,ih,pow_succ',mul_assoc]

theorem Orbit.invariant (a : Orbit S h z) (b : Orbit S h w) (i j : ι) :
    chord z w (S i) (S j) = chord z w i j := by
  rw [chord,chord,a.step,b.step,← mul_sub,norm_mul]
  rw [show ‖root h‖ = 1 from Circle.norm_coe _, one_mul]

theorem Orbit.visits (a : Orbit S h z) (b : Orbit S h w) (c : Approx h Q) (hr : 0 ≤ r) :
    Visits S (chord z w) Q r (4 + 2*r*Q) := by
  constructor
  · intro i j
    simpa only [near,chord,a.pow] using c.chord_visits hr (a.unit i) (b.unit j)
  intro i j
  simp only [near,chord,b.pow, norm_sub_rev (z i)]
  exact c.chord_visits hr (b.unit j) (a.unit i)

theorem power_chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (n : ℕ) :
    ‖x^n - y^n‖ ≤ n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,hx,norm_pow,hy,one_pow,mul_one,one_mul,Nat.cast_succ]
    linarith

theorem Orbit.separation (a : Orbit S h z) (b : Orbit S h w) (hq : 0 < Q)
    (hz : ∀ i, z i ^ Q = Complex.I) (hw : ∀ i, w i ^ Q = -Complex.I) (i j : ι) :
    2 / (Q:ℝ) ≤ chord z w i j := by
  have h₁ := power_chord (a.unit i) (b.unit j) Q
  rw [hz,hw,sub_neg_eq_add,← two_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat] at h₁
  rw [div_le_iff₀ (by positivity : (0:ℝ) < Q),mul_comm]
  exact h₁

end CriticalAMO.Wronskian
