module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite diagonal estimate by averaging Wronskians (Q4)

Use the crossed AM-GM bound so that every translate can be counted
against the same product probability. There is no regularity assumption
on either of the two norm profiles.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Finset

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι}
  {a d D : ι → ι → ℝ} {u v : ι → ℝ} {Q : ℕ} {L r C : ℝ}

def near (d : ι → ι → ℝ) (r : ℝ) (i j : ι) : ℝ := if d i j ≤ r then 1 else 0

omit [Fintype ι] in
theorem near_nonneg (i j : ι) : 0 ≤ near d r i j := by unfold near; split <;> simp

def H (d D : ι → ι → ℝ) (u v : ι → ℝ) (r : ℝ) :=
  ∑ i, ∑ j, near d r i j * (u i * v j) * D i j

def Visits (S : Equiv.Perm ι) (d : ι → ι → ℝ) (Q : ℕ) (r L : ℝ) : Prop :=
  (∀ i j, (∑ l ∈ range Q, near d r ((S^l) i) j) ≤ L) ∧
  (∀ i j, (∑ l ∈ range Q, near d r i ((S^l) j)) ≤ L)

omit [Fintype ι] in
theorem invariant_pow (ha : ∀ i j, a (S i) (S j) = a i j) (n : ℕ) (i j : ι) :
    a ((S^n) i) ((S^n) j) = a i j := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ha,ih]

theorem cross_aux (ha : ∀ i j, a (S i) (S j) = a i j)
    (hm : ∀ i j, (∑ l ∈ range Q, a ((S^l) i) j) ≤ L)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    (∑ i, ∑ j, ∑ l ∈ range Q, a i j * (u i ^ 2 * v ((S^l) j) ^ 2)) ≤ L := by
  calc
    _ = ∑ i, ∑ j, (∑ l ∈ range Q, a ((S^l) i) j) * (u i ^ 2 * v j ^ 2) := by
      simp only [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, sum_comm (s := univ) (t := range Q)]
      refine sum_congr rfl fun l _ => ?_
      rw [← Equiv.sum_comp (S^l) (fun j => a ((S^l) i) j * (u i ^ 2 * v j ^ 2))]
      exact sum_congr rfl fun j _ => by rw [invariant_pow ha]
    _ ≤ ∑ i, ∑ j, L * (u i ^ 2 * v j ^ 2) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_right (hm i j) (by positivity)
    _ = L := by simp only [← mul_sum,hv,mul_one,hu]

theorem cross (ha : ∀ i j, a (S i) (S j) = a i j) (hp : ∀ i j, 0 ≤ a i j)
    (hm : ∀ i j, (∑ l ∈ range Q, a ((S^l) i) j) ≤ L)
    (hn : ∀ i j, (∑ l ∈ range Q, a i ((S^l) j)) ≤ L)
    (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    (∑ i, ∑ j, ∑ l ∈ range Q, a i j * (u i * v j) * (u ((S^l) i) * v ((S^l) j))) ≤ L := by
  have h₁ := cross_aux ha hm hu hv
  have h₂ := cross_aux (a := fun i j => a j i) (S := S) (fun i j => ha j i)
    (fun i j => hn j i) hv hu
  rw [sum_comm] at h₂
  have he := add_le_add h₁ h₂
  simp only [← sum_add_distrib] at he
  rw [← mul_le_mul_iff_right₀ (show (0:ℝ) < 2 by norm_num),two_mul L]
  apply le_trans _ he
  simp only [mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun l _ => ?_
  linarith only [mul_nonneg (hp i j) (sq_nonneg (u i * v ((S^l) j) - v j * u ((S^l) i)))]

omit [Fintype ι] in
theorem average (hd : ∀ i j, d (S i) (S j) = d i j) (hq : 0 < Q)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hc : 0 ≤ C)
    (hb : ∀ i j, D i j ≤ u i * v j)
    (hs : ∀ i j, d i j ≤ r → D i j ≤ D (S i) (S j) + C * (u i * v j))
    (i j : ι) (hij : d i j ≤ r) :
    D i j ≤ (1/Q + C) * ∑ l ∈ range Q, u ((S^l) i) * v ((S^l) j) := by
  let f (l : ℕ) := u ((S^l) i) * v ((S^l) j)
  have ht (l : ℕ) : D i j ≤ D ((S^l) i) ((S^l) j) + C * ∑ a ∈ range l, f a := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,sum_range_succ]
      specialize hs ((S^l) i) ((S^l) j) ((invariant_pow hd _ _ _).trans_le hij)
      change D _ _ ≤ D _ _ + C * f l at hs
      linarith
  let X := ∑ l ∈ range Q, f l
  have hl (l : ℕ) (h : l ∈ range Q) : D i j - C*X ≤ f l := by
    have hy : (∑ a ∈ range l, f a) ≤ X :=
      sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp h).le)
        (fun _ _ _ => mul_nonneg (hu _) (hv _))
    rw [sub_le_iff_le_add]
    exact (ht l).trans (add_le_add (hb _ _) (mul_le_mul_of_nonneg_left hy hc))
  have hsum := sum_le_sum hl
  rw [sum_const,card_range,nsmul_eq_mul] at hsum
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast hq
  change D i j ≤ (1/(Q:ℝ)+C) * X
  rw [add_mul,one_div,inv_mul_eq_div,← sub_le_iff_le_add,le_div_iff₀ hQ,mul_comm]
  exact hsum

theorem diagonal_bound (hd : ∀ i j, d (S i) (S j) = d i j) (hq : 0 < Q)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu' : ∑ i, u i ^ 2 = 1) (hv' : ∑ i, v i ^ 2 = 1) (hc : 0 ≤ C)
    (hb : ∀ i j, D i j ≤ u i * v j)
    (hs : ∀ i j, d i j ≤ r → D i j ≤ D (S i) (S j) + C * (u i * v j))
    (hm : Visits S d Q r L) :
    H d D u v r ≤ L * (1/Q+C) := by
  have ha (i j : ι) : near d r (S i) (S j) = near d r i j := by simp [near,hd]
  have h := cross ha near_nonneg hm.1 hm.2 hu' hv'
  apply le_trans _ (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(Q:ℝ)+C))
  simp only [H,sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : d i j ≤ r
  · have h₁ := average hd hq hu hv hc hb hs i j hij
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (near_nonneg (d := d) (r := r) i j)
      (mul_nonneg (hu i) (hv j)))
    rw [mul_comm (1/(Q:ℝ)+C),← mul_assoc _ _ (1/(Q:ℝ)+C), mul_sum, sum_mul] at h₂
    exact h₂
  simp [near,hij]

end CriticalAMO.Wronskian
