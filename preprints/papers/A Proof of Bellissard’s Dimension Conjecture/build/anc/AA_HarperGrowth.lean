module

public import AA_HarperOrbit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Deterministic block bounds for the Harper projection

This file isolates the averaging of overlapping blocks in (H9), and the
bootstrap to (H3). The ergodic and geometric input is kept separate from
the deterministic estimates.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Filter
open scoped Topology

/-- Sum over all starting offsets simultaneously. The first and last
partial blocks together cost at most `k * M` after averaging. -/
theorem sliding_block_bound
    {k n : ℕ} {P g : ℕ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ i, 0 ≤ g i)
    (hs : ∀ i, i < n → P (i + 1) ≤ P i + M)
    (hb : ∀ i, i + k ≤ n → P (i + k) ≤ P i + g i) :
    (k : ℝ) * (P n - P 0 - k * M) ≤ ∑ i ∈ Finset.range n, g i := by
  have hseg (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) :
      P j ≤ P i + ((j : ℝ) - i) * M := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have hstep := hs j (by omega)
      have hprev := ih (by omega)
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  by_cases hn : n < k
  · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ?_)
      (Finset.sum_nonneg (fun i _ => hg i))
    have hmk := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn.le) hM
    have h0 := hseg 0 n (Nat.zero_le _) le_rfl
    rw [Nat.cast_zero] at h0
    linarith
  let l := n - k
  have hln : l + k = n := by omega
  have hreal : (l : ℝ) + k = n := by exact_mod_cast hln
  calc
    _ = ∑ _i ∈ Finset.range k, (P n - P 0 - k * M) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range k, (P (l + i) - P i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hfirst := hseg 0 i (by omega) (by omega)
      have hlast := hseg (l + i) n (by omega) le_rfl
      rw [Nat.cast_zero] at hfirst
      rw [Nat.cast_add] at hlast
      linarith [congrArg (· * M) hreal]
    _ = ∑ i ∈ Finset.range l, (P (k + i) - P i) := by
      have ht : (∑ i ∈ Finset.range (l + k), P i) =
          ∑ i ∈ Finset.range (k + l), P i := by rw [Nat.add_comm l k]
      rw [Finset.sum_range_add, Finset.sum_range_add] at ht
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      linarith
    _ ≤ ∑ i ∈ Finset.range l, g i := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Nat.add_comm k i, sub_le_iff_le_add']
      exact hb i (by omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      (fun i _ _ => hg i)

private theorem affine_majorant {F : ℕ → ℝ} {v : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, F n ≤ v * n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, F n ≤ C + v * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let q : ℕ → ℝ := fun i => max (F i - v * i) 0
  have hq (i : ℕ) : 0 ≤ q i := le_max_right _ _
  have hs : 0 ≤ ∑ i ∈ Finset.range N, q i := Finset.sum_nonneg fun i _ => hq i
  refine ⟨_, hs, fun n => ?_⟩
  by_cases hn : n < N
  · exact sub_le_iff_le_add.mp ((le_max_left _ _).trans
      (Finset.single_le_sum (fun i _ => hq i) (Finset.mem_range.mpr hn)))
  · exact (hN n (le_of_not_gt hn)).trans (le_add_of_nonneg_left hs)

/-- The same growth constant works simultaneously for every trajectory
whose single steps and length-`k` blocks obey the specified estimates.
Only a bound on the full sliding-block average is used. -/
theorem uniform_growth_of_block_rates
    {k : ℕ} {a g : ℕ → ℝ} {u v : ℝ}
    (hk : 0 < k) (huv : u < v)
    (ha : Tendsto (fun i : ℕ => a i / i) atTop (𝓝 0))
    (hg : ∀ i, 0 ≤ g i)
    (hmean : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g i) ≤ k * (u * n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (P : ℕ → ℝ),
      (∀ i, i < n → P (i + 1) ≤ P i + a i) →
      (∀ i, i + k ≤ n → P (i + k) ≤ P i + g i) →
      P n ≤ P 0 + C + v * n := by
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  let η := (v - u) / (k : ℝ)
  have hη : 0 < η := div_pos (sub_pos.mpr huv) hk'
  have hηk : (k : ℝ) * η = v - u := mul_div_cancel₀ _ hk'.ne'
  have ha' : ∀ᶠ n : ℕ in atTop, a n ≤ η * n := by
    filter_upwards [ha.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with n hn hn'
    exact (div_le_iff₀ (Nat.cast_pos.mpr hn')).mp hn.le
  obtain ⟨A, hA, haA⟩ := affine_majorant ha'
  have hm : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g i) / k ≤ u * n := by
    filter_upwards [hmean] with n hn
    exact (div_le_iff₀' hk').2 hn
  obtain ⟨B, hB, hgB⟩ := affine_majorant hm
  refine ⟨B + k * A, add_nonneg hB (mul_nonneg hk'.le hA), ?_⟩
  intro n P hstep hblock
  have hM : 0 ≤ A + η * n := add_nonneg hA (mul_nonneg hη.le (Nat.cast_nonneg n))
  have hstep' (i : ℕ) (hi : i < n) : P (i + 1) ≤ P i + (A + η * n) :=
    (hstep i hi).trans (add_le_add_right ((haA i).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi.le) hη.le) _)) _)
  have h := (le_div_iff₀' hk').2 (sliding_block_bound hM hg hstep' hblock)
  have h' := h.trans (hgB n)
  linarith [congrArg (· * (n : ℝ)) hηk]

/-- The local tube never shrinks exponentially along the orbit. -/
def TemperedRadius (r : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ A : ℝ, ∀ i : ℕ, Real.exp (-A - η * i) ≤ r i

private theorem log_floor_growth {a x y s : ℝ} (ha : 0 ≤ a) (hs : 0 < s)
    (hy : y ≤ Real.exp a * x) : Real.log (max y s) ≤ Real.log (max x s) + a := by
  have hp := hs.trans_le (le_max_right x s)
  rw [add_comm, ← Real.log_exp a, ← Real.log_mul (Real.exp_pos _).ne' hp.ne']
  apply Real.log_le_log (hs.trans_le (le_max_right _ _))
  exact max_le (hy.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_nonneg _)))
    ((le_max_right _ _).trans (le_mul_of_one_le_left hp.le (Real.one_le_exp_iff.mpr ha)))

/-- Bootstrap local single-step and block estimates to an entire
orbit segment. The orbit can hit the reference orbit, so logarithms
are taken only after flooring the distances at the positive seed. -/
theorem shadow_of_tempered_block_bounds
    {k : ℕ} {a g r : ℕ → ℝ} {u b : ℝ}
    (hk : 0 < k) (hu : 0 ≤ u) (hub : u < b)
    (ha₀ : ∀ i, 0 ≤ a i) (ha : Tendsto (fun i : ℕ => a i / i) atTop (𝓝 0))
    (hg : ∀ i, 0 ≤ g i)
    (hmean : ∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g i) ≤ k * (u * n))
    (hr : TemperedRadius r) (c : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ D : ℕ → ℝ, D 0 ≤ Real.exp (c - b * n) →
      (∀ i, D i < r i → D (i + 1) ≤ Real.exp (a i) * D i) →
      (∀ i, (∀ t, t < k → D (i + t) < r (i + t)) →
        D (i + k) ≤ Real.exp (g i) * D i) →
      ∀ j, j ≤ n → D j < r j ∧ D j < δ := by
  obtain ⟨v, huv, hvb⟩ := exists_between hub
  obtain ⟨η, hη, hη'⟩ := exists_between (sub_pos.mpr hvb)
  obtain ⟨A, hA⟩ := hr η hη
  obtain ⟨C, -, hC⟩ := uniform_growth_of_block_rates hk huv ha hg hmean
  have hgap : 0 < b - v - η := sub_pos.mpr hη'
  have hlarge : ∀ᶠ n : ℕ in atTop, c + C + max A (-Real.log δ) < (b - v - η) * n :=
    (Tendsto.const_mul_atTop hgap tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  filter_upwards [hlarge] with n hn
  intro D hD hstep hblock
  let s := Real.exp (c - b * n)
  let P : ℕ → ℝ := fun i => Real.log (max (D i) s)
  have hs : 0 < s := Real.exp_pos _
  have h0 : P 0 = c - b * n := by
    dsimp only [P, s]
    rw [max_eq_right hD, Real.log_exp]
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have hprev (i : ℕ) (hi : i < j) := (ih i hi (by omega)).1
    have ht := hC j P
      (fun i hi => log_floor_growth (ha₀ i) hs (hstep i (hprev _ hi)))
      (fun i hi => log_floor_growth (hg i) hs
        (hblock i (fun t ht => hprev _ (by omega))))
    rw [h0] at ht
    have hD' : D j ≤ Real.exp (c - b * n + C + v * j) :=
      (le_max_left _ s).trans ((Real.log_le_iff_le_exp (hs.trans_le (le_max_right _ _))).mp ht)
    have hj' : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
    have hvj := mul_le_mul_of_nonneg_left hj' (hu.trans huv.le)
    have hηj := mul_le_mul_of_nonneg_left hj' hη.le
    constructor
    · refine hD'.trans_lt (lt_of_lt_of_le (Real.exp_lt_exp.mpr ?_) (hA j))
      linarith [le_max_left A (-Real.log δ)]
    · refine hD'.trans_lt ?_
      rw [← Real.exp_log hδ]
      exact Real.exp_lt_exp.mpr (by
        linarith [le_max_right A (-Real.log δ), mul_nonneg hη.le (Nat.cast_nonneg n)])

/-- The logarithmic formulation of (H7) gives a uniform exponential
minorant even at the finitely many initial times. -/
theorem temperedRadius_of_log {r : ℕ → ℝ} (hr : ∀ i, 0 < r i)
    (h : Tendsto (fun i : ℕ => Real.log (r i) / i) atTop (𝓝 0)) : TemperedRadius r := by
  intro η hη
  have ht : Tendsto (fun i : ℕ => -Real.log (r i) / i) atTop (𝓝 0) := by
    simpa only [neg_div, neg_zero] using h.neg
  have he : ∀ᶠ i : ℕ in atTop, -Real.log (r i) ≤ η * i := by
    filter_upwards [ht.eventually (gt_mem_nhds hη), eventually_gt_atTop 0] with i hi hi'
    exact (div_le_iff₀ (Nat.cast_pos.mpr hi')).mp hi.le
  obtain ⟨A, -, hA⟩ := affine_majorant he
  exact ⟨A, fun i => (Real.le_log_iff_exp_le (hr i)).mp (by linarith [hA i])⟩

theorem TemperedRadius.min {r s : ℕ → ℝ} (hr : TemperedRadius r)
    (hs : TemperedRadius s) : TemperedRadius (fun i => min (r i) (s i)) := by
  intro η hη
  obtain ⟨A, hA⟩ := hr η hη
  obtain ⟨B, hB⟩ := hs η hη
  refine ⟨max A B, fun i => le_min ?_ ?_⟩
  · exact (Real.exp_le_exp.mpr (by linarith [le_max_left A B])).trans (hA i)
  · exact (Real.exp_le_exp.mpr (by linarith [le_max_right A B])).trans (hB i)

/-- A relative Hölder modulus as in (H11) yields a tempered radius on
which the relative perturbation is at most any prescribed tolerance. -/
theorem temperedRadius_of_holder_modulus
    {r K : ℕ → ℝ} {η ζ : ℝ} (hη : 0 < η) (hζ : 0 < ζ)
    (hr : ∀ i, 0 < r i)
    (hrlim : Tendsto (fun i : ℕ => Real.log (r i) / i) atTop (𝓝 0))
    (hK : Tendsto (fun i : ℕ => Real.log (max 1 (K i)) / i) atTop (𝓝 0)) :
    ∃ ρ : ℕ → ℝ, TemperedRadius ρ ∧ ∀ i, 0 < ρ i ∧ ρ i ≤ r i ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ρ i → K i * t ^ ζ ≤ η := by
  let s := fun i => Real.exp ((Real.log η - Real.log (max 1 (K i))) / ζ)
  have hs (i : ℕ) : 0 < s i := Real.exp_pos _
  have hslim : Tendsto (fun i : ℕ => Real.log (s i) / i) atTop (𝓝 0) := by
    simp only [s, Real.log_exp, div_right_comm _ ζ, sub_div]
    simpa [sub_div] using ((tendsto_const_div_atTop_nhds_zero_nat (Real.log η)).sub hK).div_const ζ
  refine ⟨fun i => min (r i) (s i),
    (temperedRadius_of_log hr hrlim).min (temperedRadius_of_log hs hslim), ?_⟩
  intro i
  refine ⟨lt_min (hr i) (hs i), min_le_left _ _, ?_⟩
  intro t ht ht'
  have hpos : 0 < max 1 (K i) := zero_lt_one.trans_le (le_max_left _ _)
  refine (mul_le_mul (le_max_right 1 (K i))
    (Real.rpow_le_rpow ht (ht'.trans (min_le_right _ _)) hζ.le)
    (Real.rpow_nonneg ht ζ) hpos.le).trans ?_
  dsimp only [s]
  rw [← Real.exp_mul, div_mul_cancel₀ _ hζ.ne', Real.exp_sub, Real.exp_log hη,
    Real.exp_log hpos, mul_div_cancel₀ _ hpos.ne']

open MeasureTheory
open scoped ENNReal

variable {X Y Z : Type*} [EMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Z]
  {μ : Measure Y} {π : Y → X} {v : ℕ → X → Z} {χ : ℝ}

/-- Pointwise data after choosing one block length and discarding a fixed
initial segment. The distance in the local chart may be rescaled by a
fixed comparison factor. The two local bounds are required only while
the respective inputs remain in the chart. -/
def LocalBlockExpansion (π : Y → X) (v : ℕ → X → Z) (b : ℝ) (z : Y) : Prop :=
  ∃ (k m : ℕ) (a g r : ℕ → ℝ) (u c : ℝ),
    0 < k ∧ 0 ≤ u ∧ u < b ∧
    (∀ i, 0 ≤ a i) ∧ Tendsto (fun i : ℕ => a i / i) atTop (𝓝 0) ∧
    (∀ i, 0 ≤ g i) ∧
    (∀ᶠ n : ℕ in atTop, (∑ i ∈ Finset.range n, g i) ≤ k * (u * n)) ∧
    TemperedRadius r ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ z',
      edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
      (∀ i, i < m → dist (v i (π z)) (v i (π z')) < δ) ∧
      ∃ D : ℕ → ℝ, D 0 ≤ Real.exp (c - b * n) ∧
        (∀ i, D i < r i → D (i + 1) ≤ Real.exp (a i) * D i) ∧
        (∀ i, (∀ t, t < k → D (i + t) < r (i + t)) →
          D (i + k) ≤ Real.exp (g i) * D i) ∧
        ∀ i, D i < r i → dist (v (m + i) (π z)) (v (m + i) (π z')) ≤ D i

def OrbitBlockBounds (μ : Measure Y) (π : Y → X) (v : ℕ → X → Z) (χ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᵐ z ∂μ, LocalBlockExpansion π v (χ + ε) z

/-- The fixed-block hypotheses imply (H3), including the finite prefix
before the start of the local estimates. -/
theorem orbitNeighborhoods_of_block_bounds
    (hb : OrbitBlockBounds μ π v χ) : OrbitNeighborhoods μ π v χ := by
  intro ε δ hε hδ
  filter_upwards [hb ε hε] with z hz
  obtain ⟨k, m, a, g, r, u, c, hk, hu, hub, ha₀, ha, hg, hmean, hr, hdata⟩ := hz
  have hcontrol := shadow_of_tempered_block_bounds hk hu hub ha₀ ha hg hmean hr c hδ
  filter_upwards [hcontrol, hdata δ hδ] with n hn hlocal
  intro z' hz' i
  obtain ⟨hpre, D, h0, hs, hblock, hd⟩ := hlocal z' hz'
  by_cases hi : i.val < m
  · exact hpre i hi
  have hj : i.val - m ≤ n := (Nat.sub_le _ _).trans i.isLt.le
  obtain ⟨htube, ht⟩ := hn D h0 hs hblock _ hj
  have hdist := hd _ htube
  rw [Nat.add_sub_of_le (le_of_not_gt hi)] at hdist
  exact hdist.trans_lt ht

end CriticalAMO
