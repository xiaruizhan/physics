module

public import AA_GaussReturn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The dyadic denominator-block estimate (Q6)–(Q7) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open Real Finset

private theorem sum_lacunary (f : ℕ → ℝ) (hp : ∀ i, 0 < f i)
    (hg : ∀ i j, i < j → 2 * f i ≤ f j ∨ 2 * f j ≤ f i)
    (I : Finset ℕ) {b : ℝ} (hb : 0 ≤ b) (hu : ∀ i ∈ I, f i ≤ b) :
    ∑ i ∈ I, f i ≤ 2 * b := by
  induction I using Finset.strongInductionOn generalizing b with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hb
    obtain ⟨m,hm,hmax⟩ := I.exists_max_image f hI
    have ha : ∀ i ∈ I.erase m, f i ≤ f m / 2 := by
      intro i hi
      obtain ⟨hn,hi⟩ := mem_erase.mp hi
      rcases lt_or_gt_of_ne hn with h | h
      · rcases hg i m h with hh | hh <;> linarith only [hh, hp m, hmax i hi]
      · rcases hg m i h with hh | hh <;> linarith only [hh, hp m, hmax i hi]
    rw [← I.add_sum_erase f hm]
    have hs := ih _ (erase_ssubset hm) (half_pos (hp m)).le ha
    linarith only [hs,hu m hm]

def dyad (i : ℕ) : ℝ := (1/2:ℝ)^i

theorem dyad_pos (i : ℕ) : 0 < dyad i := by unfold dyad; positivity

theorem dyad_lacunary {i j : ℕ} (h : i < j) : 2 * dyad j ≤ dyad i := by
  have ht := pow_le_pow_of_le_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    (show i+1 ≤ j from h)
  rw [pow_succ] at ht
  unfold dyad
  linarith only [ht]

/-- Geometric decay on the two sides of the crossover gives the
square-root digit gain. I need not be an interval or a complete block. -/
theorem sum_dyadic_min {q Q : ℝ} (hq : 0 < q) (hQ : 0 < Q) (I : Finset ℕ) :
    (∑ i ∈ I, min (1 / (((1:ℝ)/2)^i * q)) (((1:ℝ)/2)^i * Q)) ≤
      4 * Real.sqrt (Q/q) := by
  let f i := 1 / (dyad i * q)
  let g i := dyad i * Q
  have hp (i : ℕ) : 0 < f i := one_div_pos.mpr (mul_pos (dyad_pos _) hq)
  have hp' (i : ℕ) : 0 < g i := mul_pos (dyad_pos _) hQ
  have hg (i j : ℕ) (h : i < j) : 2 * f i ≤ f j := by
    have hh := mul_le_mul_of_nonneg_right (dyad_lacunary h) hq.le
    rw [mul_assoc] at hh
    unfold f
    rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos (dyad_pos _) hq) (mul_pos (dyad_pos _) hq)]
    simpa using hh
  have hg' (i j : ℕ) (h : i < j) : 2 * g j ≤ g i := by
    unfold g
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (dyad_lacunary h) hQ.le
  have he (i) : f i * g i = Q/q := by
    have h := dyad_pos i
    unfold f g
    field_simp
  change (∑ i ∈ I, min (f i) (g i)) ≤ _
  rw [← sum_filter_add_sum_filter_not I (fun i => f i ≤ g i)]
  have h₁ := sum_lacunary f hp (fun i j h => Or.inl (hg i j h))
    (I.filter (fun i => f i ≤ g i)) (sqrt_nonneg (Q/q)) (fun i hi => by
      apply Real.le_sqrt_of_sq_le
      rw [sq,← he i]
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hi).2 (hp i).le)
  have h₂ := sum_lacunary g hp' (fun i j h => Or.inr (hg' i j h))
    (I.filter (fun i => ¬ f i ≤ g i)) (sqrt_nonneg (Q/q)) (fun i hi => by
      apply Real.le_sqrt_of_sq_le
      rw [sq,← he i]
      exact mul_le_mul_of_nonneg_right (le_of_not_ge (mem_filter.mp hi).2) (hp' i).le)
  refine (add_le_add ((sum_le_sum (fun _ _ => min_le_left _ _)).trans h₁)
    ((sum_le_sum (fun _ _ => min_le_right _ _)).trans h₂)).trans_eq ?_
  ring

/-- Denominators indexed with q₀=1 and with a zero-based digit path.
The terminal rational may have last partial quotient one. -/
structure DenomData (a q : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < a i
  zero : q 0 = 1
  one : q 1 = a 0
  succ : ∀ j, q (j+2) = a (j+1) * q (j+1) + q j

variable {a q : ℕ → ℕ}

theorem DenomData.mono (d : DenomData a q) : Monotone q := by
  apply monotone_nat_of_le_succ
  rintro (_|j)
  · rw [d.zero,d.one]
    exact d.pos _
  · rw [d.succ]
    exact (Nat.le_mul_of_pos_left _ (d.pos _)).trans (Nat.le_add_right _ _)

theorem DenomData.positive (d : DenomData a q) (j : ℕ) : 0 < q j :=
  lt_of_lt_of_le (by rw [d.zero]; decide) (d.mono (Nat.zero_le _))

theorem DenomData.double (d : DenomData a q) (N : ℕ) : 2^N ≤ q (2*N) := by
  induction N with
  | zero => simp [d.zero]
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ 2 n,d.succ]
    have hm := (d.mono (Nat.le_succ (2*n))).trans (Nat.le_mul_of_pos_left _ (d.pos (2*n+1)))
    rw [Nat.mul_two]
    exact Nat.add_le_add (ih.trans hm) ih

theorem DenomData.sqrt_ratio (d : DenomData a q) (j : ℕ) :
    sqrt ((q (j+1):ℝ) / q j) ≤ 2 * sqrt (a j : ℝ) := by
  have hp : 0 < (q j:ℝ) := Nat.cast_pos.mpr (d.positive j)
  have hu : q (j+1) ≤ a j * q j + q j := by
    cases j with
    | zero => simp [d.zero,d.one]
    | succ j => rw [d.succ]; exact Nat.add_le_add_left (d.mono (Nat.le_succ _)) _
  have hm : (q (j+1):ℝ) ≤ (a j:ℝ) * q j + q j := by exact_mod_cast hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (by positivity),div_le_iff₀ hp]
  have hh : (1:ℝ) ≤ a j := by exact_mod_cast d.pos j
  nlinarith [mul_le_mul_of_nonneg_right hh hp.le]

theorem dyad_le_one (i : ℕ) : dyad i ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem DenomData.block (d : DenomData a q) {r : ℝ} (hr : r ≤ 1)
    {n : ℕ} (hn : 1 / (q (n+1) : ℝ) ≤ r) :
    ∃ j ≤ n, 1 / (q (j+1) : ℝ) ≤ r ∧ r ≤ 1 / (q j : ℝ) := by
  induction n with
  | zero => exact ⟨0,le_rfl,hn,by simpa [d.zero] using hr⟩
  | succ n ih =>
    rcases le_total r (1 / (q (n+1) : ℝ)) with h | h
    · exact ⟨n+1,le_rfl,hn,h⟩
    obtain ⟨j,hj,hb⟩ := ih h
    exact ⟨j,hj.trans (Nat.le_succ _),hb⟩

theorem DenomData.block_lt (d : DenomData a q) {j i N : ℕ} (hi : i < N)
    (hj : dyad i ≤ 1 / (q j : ℝ)) : j < 2*N := by
  by_contra! h
  have hd : (2:ℝ)^N ≤ (q j:ℝ) := by exact_mod_cast (d.double N).trans (d.mono h)
  have hl := hj.trans (one_div_le_one_div_of_le (by positivity) hd)
  rw [← one_pow N (M := ℝ),← div_pow] at hl
  change dyad i ≤ dyad N at hl
  linarith only [hl,dyad_lacunary hi,dyad_pos i]


private def blockCost (q : ℕ → ℕ) (j i : ℕ) : ℝ :=
  min (1 / (dyad i * q j)) (dyad i * q (j+1))

private theorem cost_nonneg (q : ℕ → ℕ) (j i : ℕ) : 0 ≤ blockCost q j i := by
  have hp := dyad_pos i
  unfold blockCost
  positivity

theorem DenomData.total (d : DenomData a q) {C : ℝ}
    (hC : ∀ m : ℕ, (∑ j ∈ range m, sqrt (a j : ℝ)) ≤ C * m) (N : ℕ) :
    (∑ i ∈ range N, (∑ j ∈ range (2*N),
      min (1 / (dyad i * q j)) (dyad i * q (j+1)))) ≤ 16*C*N := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range (2*N), 8 * sqrt (a j:ℝ) := by
      refine sum_le_sum fun j _ => ?_
      exact (sum_dyadic_min (Nat.cast_pos.mpr (d.positive j))
        (Nat.cast_pos.mpr (d.positive (j+1))) (range N)).trans
        (by linarith only [d.sqrt_ratio j])
    _ ≤ _ := by
      rw [← mul_sum]
      have h := hC (2*N)
      push_cast at h
      linarith only [h]

theorem dyad_anti : Antitone dyad :=
  fun _ _ h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem log_length {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (he : δ ≤ dyad (N-1)) :
    N * Real.log 2 ≤ Real.log (32/δ) := by
  have hN : 2^N ≤ (32:ℝ)/δ := by
    have he' : dyad (N-1) * 2^N ≤ 32 := by
      cases N with
      | zero => norm_num [dyad]
      | succ n =>
        simp only [Nat.succ_sub_one,dyad,div_pow,one_pow,pow_succ]
        rw [← mul_assoc,one_div,inv_mul_cancel₀ (by positivity)]
        norm_num
    rw [le_div_iff₀' hδ]
    exact (mul_le_mul_of_nonneg_right he (by positivity)).trans he'
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) hN

/-- (Q7) directly from (Q6) and the final small-scale bound.
Any dyadic truncation whose last included radius is ≥ δ is allowed.
The bound is independent of the terminal convergent n. -/
theorem DenomData.Q7 (d : DenomData a q) {H : ℝ → ℝ} {K C δ : ℝ} {n N : ℕ}
    (hn : 0 < n) (hK : 0 ≤ K) (hc : 0 ≤ C) (hδ : 0 < δ)
    (hC : ∀ m : ℕ, (∑ j ∈ range m, sqrt (a j : ℝ)) ≤ C * m)
    (hQ : ∀ j < n, ∀ r : ℝ, δ ≤ r → 1 / (q (j+1) : ℝ) ≤ r → r ≤ 1 / (q j : ℝ) →
      H r / r ≤ K * (1 + min (1 / (r * q j)) (r * q (j+1))))
    (ht : ∀ r : ℝ, δ ≤ r → r < 1 / (q n : ℝ) → H r / r ≤ K)
    (he : δ ≤ dyad (N-1)) :
    (∑ i ∈ range N, H (dyad i) / dyad i) ≤
      (1+16*C) / Real.log 2 * K * Real.log (32/δ) := by
  have hcost (i) (hi : i ∈ range N) :
      H (dyad i) / dyad i ≤ K * (1 + ∑ j ∈ range (2*N), blockCost q j i) := by
    have hi' := mem_range.mp hi
    have hr := he.trans (dyad_anti (show i ≤ N-1 by omega))
    rcases lt_or_ge (dyad i) (1 / (q n : ℝ)) with h | h
    · exact (ht _ hr h).trans (le_mul_of_one_le_right hK (le_add_of_nonneg_right
        (sum_nonneg (fun j _ => cost_nonneg q j i))))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨j,hj,h₁,h₂⟩ := d.block (dyad_le_one i) h
    exact (hQ j (Nat.lt_succ_of_le hj) _ hr h₁ h₂).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (single_le_sum
        (f := fun j => blockCost q j i) (fun j _ => cost_nonneg q j i)
        (mem_range.mpr (d.block_lt hi' h₂)))) hK)
  refine (sum_le_sum hcost).trans ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hL := log_length hδ he
  have h2 := log_two_pos
  calc
    _ ≤ K * (N + 16*C*N) := mul_le_mul_of_nonneg_left (add_le_add le_rfl (d.total hC N)) hK
    _ = (1+16*C) / Real.log 2 * K * (N * Real.log 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hL (by positivity)


end CriticalAMO.Gauss
