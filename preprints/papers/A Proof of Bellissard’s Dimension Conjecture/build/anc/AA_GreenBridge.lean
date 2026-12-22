module

public import AA_Phase
public import Mathlib.Analysis.Real.Sqrt

/-! # The full-line Harper equation and the genuine Hilbert space spectrum -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper
open Filter Topology
open scoped ENNReal

def V (α θ : ℝ) (n : ℤ) : ℂ := ((2 * Real.cos (2 * Real.pi * (n * α + θ)) : ℝ) : ℂ)

def Solves (α θ E : ℝ) (u : ℤ → ℂ) : Prop :=
  ∀ n, u (n+1) + u (n-1) + V α θ n * u n = (E : ℂ) * u n

theorem tends_zero (v : Space) {f : ℕ → ℤ} (hf : Function.Injective f) :
    Tendsto (fun n => ‖v (f n)‖) atTop (𝓝 0) := by
  have h : Tendsto f atTop cofinite := Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite
  have ht : Summable (fun n => ‖v n‖ ^ 2) := by
    simpa using (v.memℓp.summable (by simp : 0 < (2 : ℝ≥0∞).toReal))
  simpa [Function.comp_def] using (ht.tendsto_cofinite_zero.comp h).sqrt

theorem cross_zero (v : Space) {u : ℤ → ℂ} {C : ℝ} (hb : ∀ i, ‖u i‖ ≤ C)
    {f : ℕ → ℤ} (hf : Function.Injective f) (g : ℕ → ℤ) :
    Tendsto (fun n => v (f n) * u (g n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n => ‖v (f n)‖ * C) (fun n => ?_) ?_
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · simpa using (tends_zero v hf).mul_const C

def W (v : Space) (u : ℤ → ℂ) (i : ℤ) :=
  v i * u (i+1) - v (i+1) * u i

theorem wronskian_zero (v : Space) {u : ℤ → ℂ} {C : ℝ} (hb : ∀ i, ‖u i‖ ≤ C)
    {f : ℕ → ℤ} (hf : Function.Injective f) :
    Tendsto (fun n => W v u (f n)) atTop (𝓝 0) := by
  have h : Function.Injective (fun n => f n + 1) := by
    intro a b hab
    exact hf (add_right_cancel hab)
  simpa [W] using (cross_zero v hb hf (fun n => f n + 1)).sub (cross_zero v hb h f)

theorem jump {α θ E : ℝ} {u : ℤ → ℂ} (hu : Solves α θ E u) (v : Space) (i : ℤ) :
    W v u i - W v u (i-1) = (E • v - phaseH α θ v : Space) i * u i := by
  change _ = ((E : ℂ) * v i - phaseH α θ v i) * u i
  rw [phaseH_apply]
  unfold W
  rw [sub_add_cancel]
  have hi := hu i
  unfold V at hi
  linear_combination v i * hi

/-- A single square-summable Green column rules out every bounded solution
nonvanishing at its source. This does not require an inverse operator. -/
theorem no_green_column {α θ E : ℝ} {u : ℤ → ℂ} {C : ℝ}
    (hu : Solves α θ E u) (hb : ∀ i, ‖u i‖ ≤ C) {j : ℤ} (hj : u j ≠ 0)
    (v : Space) (hv : E • v - phaseH α θ v = lp.single 2 j (1 : ℂ)) : False := by
  let δ : Space := lp.single 2 j (1 : ℂ)
  change E • v - phaseH α θ v = δ at hv
  have hjump (i : ℤ) : W v u i - W v u (i-1) = δ i * u i := by
    rw [jump hu, hv]
  have heq (i : ℤ) (hi : i ≠ j) : W v u i = W v u (i-1) := by
    apply sub_eq_zero.mp
    rw [hjump, show δ i = 0 from lp.single_apply_ne _ _ _ hi, zero_mul]
  have hpos (n : ℕ) : W v u (j+n) = W v u j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [heq _ (by omega), show j + (↑(n+1) : ℤ) - 1 = j + n by omega, ih]
  have hneg (n : ℕ) : W v u (j-1-n) = W v u (j-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show j-1-(↑(n+1) : ℤ) = j-1-n-1 by omega, ← heq _ (by omega), ih]
  have hr := wronskian_zero v hb (f := fun n : ℕ => j+n)
    (fun _ _ h => by dsimp at h; omega)
  have hl := wronskian_zero v hb (f := fun n : ℕ => j-1-n)
    (fun _ _ h => by dsimp at h; omega)
  simp_rw [hpos] at hr
  simp_rw [hneg] at hl
  have h0 := hjump j
  rw [tendsto_nhds_unique tendsto_const_nhds hr, tendsto_nhds_unique tendsto_const_nhds hl,
    show δ j = 1 from lp.single_apply_self _ _ _, one_mul, sub_zero] at h0
  exact hj h0.symm

/-- A bounded solution at any single phase forces spectral membership at
that phase, with no recurrence or arithmetic assumption. -/
theorem mem_of_bounded {α θ E : ℝ} {u : ℤ → ℂ} {C : ℝ}
    (hu : Solves α θ E u) (hb : ∀ i, ‖u i‖ ≤ C) {j : ℤ} (hj : u j ≠ 0) :
    E ∈ spectrum ℝ (phaseH α θ) := by
  by_contra h
  have ht := spectrum.notMem_iff.mp h
  let δ : Space := lp.single 2 j (1 : ℂ)
  obtain ⟨v,hv⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp ht).2 δ
  change E • v - phaseH α θ v = δ at hv
  exact no_green_column hu hb hj v hv

theorem mem_H_of_bounded {α θ E : ℝ} {u : ℤ → ℂ} {C : ℝ}
    (hα : Irrational α) (hu : Solves α θ E u) (hb : ∀ i, ‖u i‖ ≤ C)
    {j : ℤ} (hj : u j ≠ 0) : E ∈ spectrum ℝ (H α) := by
  rw [← spectrum_phaseH ℝ hα θ]
  exact mem_of_bounded hu hb hj

end CriticalAMO.Harper
