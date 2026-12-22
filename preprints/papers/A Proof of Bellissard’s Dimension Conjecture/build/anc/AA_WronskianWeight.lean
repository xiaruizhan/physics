module

public import AA_WronskianScale

/-! # A truncated reciprocal phase distance summed against the Wronskians -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Finset Gauss

variable {ι : Type*} {d D : ι → ι → ℝ} {u v : ι → ℝ} {δ : ℝ}

theorem dyad_reciprocal (N : ℕ) (i j : ι) :
    1 / max (dyad N) (d i j) ≤
      1 + ∑ l ∈ range N, near d (dyad l) i j / dyad l := by
  induction N with
  | zero =>
    simp only [range_zero,sum_empty,add_zero]
    exact div_le_one_of_le₀ (le_max_of_le_left (by simp [dyad])) (by unfold dyad; positivity)
  | succ N ih =>
    rw [sum_range_succ,← add_assoc]
    apply le_trans _ (add_le_add_left ih _)
    by_cases h : d i j ≤ dyad N
    · rw [max_eq_left h, near, ite_eq_left h]
      refine (one_div_le_one_div_of_le (dyad_pos (N+1)) (le_max_left _ _)).trans_eq ?_
      rw [show dyad (N+1) = dyad N * (1/2) by simp [dyad,pow_succ]]
      ring
    rw [max_eq_right (le_of_not_ge h),max_eq_right ((dyad_anti (Nat.le_succ _)).trans
      (le_of_not_ge h)),near,ite_eq_right h,zero_div,add_zero]

theorem exists_cutoff (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ∃ N : ℕ, dyad N ≤ δ ∧ δ ≤ dyad (N-1) := by
  have h : ∃ N : ℕ, dyad N < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
  refine ⟨Nat.find h, (Nat.find_spec h).le, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find h) with hn | hn
  · rw [hn]
    simpa [dyad] using h₁
  exact le_of_not_gt (Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega))

variable [Fintype ι]

def weighted (d D : ι → ι → ℝ) (u v : ι → ℝ) (δ : ℝ) :=
  ∑ i, ∑ j, (u i * v j) * D i j / max δ (d i j)

theorem mass (hu : ∑ i, u i ^ 2 = 1) (hv : ∑ j, v j ^ 2 = 1) :
    (∑ i, ∑ j, (u i*v j)^2) = 1 := by
  simp only [mul_pow,← mul_sum,hv,mul_one,hu]

theorem weighted_le (hu : ∀ i, 0 ≤ u i) (hv : ∀ j, 0 ≤ v j)
    (hu' : ∑ i, u i ^ 2 = 1) (hv' : ∑ j, v j ^ 2 = 1)
    (hd : ∀ i j, 0 ≤ D i j) (hb : ∀ i j, D i j ≤ u i * v j)
    {N : ℕ} (hn : dyad N ≤ δ) :
    weighted d D u v δ ≤ 1 + ∑ l ∈ range N, H d D u v (dyad l) / dyad l := by
  conv_rhs => lhs; rw [← mass hu' hv']
  simp only [H,sum_div]
  rw [sum_comm (s := range N),← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm (s := range N),← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hp := mul_nonneg (hu i) (hv j)
  have hw := (one_div_le_one_div_of_le (lt_max_of_lt_left (dyad_pos N) : 0 < max (dyad N) (d i j))
    (max_le_max_right (d i j) hn))
  rw [← mul_one_div ((u i*v j) * D i j)]
  apply (mul_le_mul_of_nonneg_left (hw.trans (dyad_reciprocal _ i j))
    (mul_nonneg hp (hd i j))).trans
  rw [mul_add,mul_one,mul_sum,pow_two]
  refine add_le_add (mul_le_mul_of_nonneg_left (hb i j) hp) ?_
  exact sum_le_sum fun _ _ => by apply le_of_eq; ring

def Arithmetic (h : ℝ) (Q : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ (a q : ℕ → ℕ) (n : ℕ), DenomData a q ∧ 0 < n ∧ q n = Q ∧
    (∀ j ≤ n, Approx h (q j)) ∧
    (∀ m : ℕ, (∑ j ∈ range m, Real.sqrt (a j : ℝ)) ≤ K * m)

variable {h K C : ℝ} {Q : ℕ} {S : Equiv.Perm ι} {z w : ι → ℂ}

omit [Fintype ι] in
theorem Arithmetic.pos (ha : Arithmetic h Q K) : 0 < Q := by
  obtain ⟨_,_,q,n,hd,_,rfl,_⟩ := ha
  exact hd.positive n

theorem Profile.weight (p : Profile S h z w D u v δ C) (ha : Arithmetic h Q K)
    (hz : ∀ i, z i ^ Q = Complex.I) (hw : ∀ i, w i ^ Q = -Complex.I)
    (hd : ∀ i j, 0 ≤ D i j) (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    weighted (chord z w) D u v δ ≤ 1 + logCost C K * Real.log (32/δ) := by
  obtain ⟨hK,a,q,n,d,hn,rfl,hab,hC⟩ := ha
  obtain ⟨N,hN,he⟩ := exists_cutoff hδ h₁
  exact (weighted_le p.up p.vp p.mass₁ p.mass₂ hd p.bound hN).trans
    (add_le_add le_rfl (p.Q7 d hn hz hw hab hK hδ hC he))

end CriticalAMO.Wronskian
