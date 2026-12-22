module

public import AA_GreenBridge
public import AA_Resolvent

/-! # Recovering bounded Harper states from the full spectrum

Compare translated window maxima in ℓ², not with the maximum over the
whole line. A doubled window is covered by two translates of the original
one; this lets us locate a peak with a uniformly small local residual. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper
open Filter Topology
open scoped ENNReal

theorem square_sum (u : Space) : HasSum (fun n => ‖u n‖ ^ 2) (‖u‖ ^ 2) := by
  simpa using lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) u

theorem window_sum (u : Space) (I : Finset ℤ) :
    HasSum (fun n : ℤ => ∑ i ∈ I, ‖u (n+i)‖ ^ 2) (I.card * ‖u‖ ^ 2) := by
  have h (i : ℤ) : HasSum (fun n : ℤ => ‖u (n+i)‖ ^ 2) (‖u‖ ^ 2) :=
    (Equiv.addRight i).hasSum_iff.mpr (square_sum u)
  simpa using hasSum_sum (s := I) (f := fun i n : ℤ => ‖u (n+i)‖ ^ 2)
    (a := fun _ => ‖u‖ ^ 2) (fun i _ => h i)

def win (R : ℕ) : Finset ℤ := Finset.Icc (-(R : ℤ)) R

theorem mem_win {i : ℤ} {R : ℕ} : i ∈ win R ↔ -(R : ℤ) ≤ i ∧ i ≤ R :=
  Finset.mem_Icc

/-- Given a vector and error in ℓ², one local peak controls the vector
and the residual throughout a window of prescribed size. -/
theorem peak (u d : Space) (R : ℕ) (K : ℝ)
    (hsmall : K^2 * ((win (2*R)).card * ‖d‖ ^ 2) < ‖u‖ ^ 2) :
    ∃ j : ℤ, u j ≠ 0 ∧ ∀ i ∈ win R,
      ‖u (j+i)‖ ≤ 2 * ‖u j‖ ∧ K * ‖d (j+i)‖ ≤ 2 * ‖u j‖ := by
  have hz : (0 : ℤ) ∈ win R := mem_win.mpr (by omega)
  choose k hk hmax using fun n : ℤ =>
    (win R).exists_max_image (fun i => ‖u (n+i)‖ ^ 2) ⟨0,hz⟩
  let A (n : ℤ) := ‖u (n+k n)‖ ^ 2
  let B (n : ℤ) := ∑ i ∈ win (2*R), ‖d (n+i)‖ ^ 2
  have ha (n : ℤ) : 0 ≤ A n := sq_nonneg _
  have hb (n : ℤ) : 0 ≤ B n := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : Summable A := Summable.of_nonneg_of_le ha (fun n =>
    Finset.single_le_sum (f := fun i => ‖u (n+i)‖ ^ 2)
      (fun _ _ => sq_nonneg _) (hk n)) (window_sum u (win R)).summable
  have hle : ‖u‖ ^ 2 ≤ ∑' n, A n := hasSum_le (fun n => by
    simpa [A] using hmax n 0 hz) (square_sum u) hs.hasSum
  have hex : ∃ n : ℤ, A (n + -(R : ℤ)) + A (n + R) + K^2 * B n < 4 * A n := by
    by_contra! h
    have shift_sum (r : ℤ) : HasSum (fun n => A (n+r)) (∑' n, A n) :=
      (Equiv.addRight r).hasSum_iff.mpr hs.hasSum
    have hsum := hasSum_le h (hs.hasSum.mul_left 4)
      (((shift_sum (-(R : ℤ))).add (shift_sum R)).add
        ((window_sum d (win (2*R))).mul_left (K^2)))
    linarith [sq_nonneg ‖u‖]
  obtain ⟨n,hn⟩ := hex
  have h0 : 0 ≤ K^2 * B n := mul_nonneg (sq_nonneg _) (hb _)
  have h1 : 0 < A n := by linarith [ha (n + -(R : ℤ)),ha (n + R)]
  refine ⟨n + k n, ?_, ?_⟩
  · intro he
    simp [A, he] at h1
  intro i hi
  have hk' := mem_win.mp (hk n)
  have hi' := mem_win.mp hi
  have hu : ‖u (n + k n + i)‖ ^ 2 ≤ 4 * A n := by
    by_cases h : k n + i ≤ 0
    · have hm := hmax (n + -(R : ℤ)) (k n + i + R) (mem_win.mpr (by omega))
      rw [show n + -(R : ℤ) + (k n+i+R) = n + k n + i by omega] at hm
      exact hm.trans (show A (n + -(R : ℤ)) ≤ _ by linarith [ha (n+R)])
    · have hm := hmax (n + R) (k n + i - R) (mem_win.mpr (by omega))
      rw [show n + R + (k n+i-R) = n + k n + i by omega] at hm
      exact hm.trans (show A (n + R) ≤ _ by linarith [ha (n + -(R : ℤ))])
  have hd : (K * ‖d (n + k n + i)‖) ^ 2 ≤ 4 * A n := by
    rw [mul_pow, add_assoc n]
    refine (mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j => ‖d (n+j)‖ ^ 2) (fun _ _ => sq_nonneg _)
      (show k n + i ∈ win (2*R) from mem_win.mpr (by omega))) (sq_nonneg K)).trans ?_
    change K^2 * B n ≤ _
    linarith [ha (n+R),ha (n + -(R : ℤ))]
  unfold A at hu hd
  constructor
  · nlinarith [norm_nonneg (u (n+k n))]
  · nlinarith [norm_nonneg (u (n+k n))]

open scoped InnerProductSpace in
theorem phase_selfAdjoint (α θ : ℝ) : IsSelfAdjoint (phaseH α θ) := by
  let D := lp.mapCLM 2 (fun n : ℤ => cosineMultiplier (2 * Real.pi * (n * α + θ)))
      (by norm_num : (0 : ℝ) ≤ 2) (fun _ => norm_cosineMultiplier_le _)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro u v
  have hD : ⟪D u, v⟫_ℂ = ⟪u, D v⟫_ℂ := by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    apply tsum_congr
    intro n
    change ⟪V α θ n • u n, v n⟫_ℂ = ⟪u n, V α θ n • v n⟫_ℂ
    rw [inner_smul_left, inner_smul_right, V, Complex.conj_ofReal]
  change ⟪shift 1 u + shift (-1) u + D u, v⟫_ℂ =
    ⟪u, shift 1 v + shift (-1) v + D v⟫_ℂ
  simp only [inner_add_left, inner_add_right, inner_shift, hD, neg_neg]
  rw [add_comm ⟪u, shift (-1) v⟫_ℂ]

theorem localized {α θ E : ℝ} (h : E ∈ spectrum ℝ (phaseH α θ)) (R : ℕ) (K : ℝ) :
    ∃ (u : Space) (j : ℤ), u j ≠ 0 ∧ ∀ i ∈ win R,
      ‖u (j+i)‖ ≤ 2 * ‖u j‖ ∧
      K * ‖(E • u - phaseH α θ u : Space) (j+i)‖ ≤ 2 * ‖u j‖ := by
  let t := K^2 * (win (2*R)).card
  obtain ⟨N,hN⟩ := exists_nat_gt (t+1)
  have hN2 : t ≤ (N : ℝ)^2 := by nlinarith [sq_nonneg ((N:ℝ)-1/2)]
  have hex : ∃ u : Space, (N : ℝ) * ‖E • u - phaseH α θ u‖ < ‖u‖ := by
    by_contra! hno
    exact h (isUnit_of_lower_bound
      ((IsSelfAdjoint.algebraMap _ (.all E)).sub (phase_selfAdjoint α θ)) (n := N) hno)
  obtain ⟨u,hu⟩ := hex
  refine ⟨u, peak u _ R K ?_⟩
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hN2 (sq_nonneg _)).trans_lt ?_
  rw [← mul_pow]
  exact pow_lt_pow_left₀ hu (by positivity) (by decide)

theorem V_shift (α θ : ℝ) (j i : ℤ) :
    V α (Int.fract (θ + j*α)) i = V α θ (j+i) := by
  have h (x : ℝ) (k : ℤ) : V α (x+k) i = V α x i := by
    rw [V, V, ← add_assoc (i * α), mul_add, mul_comm _ (k : ℝ),
      Real.cos_add_int_mul_two_pi]
  rw [← h _ ⌊θ + j*α⌋, Int.fract_add_floor, V, V]
  push_cast
  ring_nf

end CriticalAMO.Harper
