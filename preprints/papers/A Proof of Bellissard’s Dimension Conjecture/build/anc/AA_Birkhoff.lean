module

public import Mathlib.Dynamics.BirkhoffSum.Maximal
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Pointwise ergodic estimates on probability spaces

We deduce almost-sure convergence of the real Birkhoff averages and
sublinear growth of the individual terms from the maximal inequality.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω} {g : Ω → ℝ}

/-- Negative mean gives an a.s. finite upper bound on every partial
sum. If the one-sided invariant set of such points were null, the
maximal ergodic theorem would force the mean to be nonnegative. -/
theorem ae_bddAbove_birkhoffSum_of_integral_neg
    [IsFiniteMeasure μ] (hT : Ergodic T μ) (hg : Integrable g μ)
    (hneg : (∫ x, g x ∂μ) < 0) :
    ∀ᵐ x ∂μ, ∃ m : ℕ, ∀ n, birkhoffSum T g n x ≤ (m : ℝ) := by
  let B := {x | ∃ m : ℕ, ∀ n, birkhoffSum T g n x ≤ (m : ℝ)}
  have hB : NullMeasurableSet B μ := by
    simp only [B, ofPred_exists, ofPred_forall]
    exact NullMeasurableSet.iUnion fun m => NullMeasurableSet.iInter fun n =>
      nullMeasurableSet_le (integrable_birkhoffSum hT.toMeasurePreserving hg).aemeasurable
        aemeasurable_const
  have hinv : T ⁻¹' B ≤ᵐ[μ] B := by
    filter_upwards with x hx
    obtain ⟨m, hm⟩ := hx
    obtain ⟨M, hM⟩ := exists_nat_gt (g x + m)
    refine ⟨M, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      rw [birkhoffSum_succ_apply']
      exact (add_le_add_right (hm n) _).trans hM.le
  rcases hT.ae_empty_or_univ_of_preimage_ae_le hB hinv with he | hf
  · have hp : ∀ᵐ x ∂μ, x ∈ {y | 0 < birkhoffSumSup T g y} := by
      filter_upwards [he] with x hx
      simp only [birkhoffSumSup, lt_iSup_iff, EReal.coe_pos]
      by_contra! hn
      have hxB : x ∈ B := ⟨0, fun n => by simpa using hn n⟩
      exact notMem_empty x (hx.mp hxB)
    have h := setIntegral_birkhoffSumSup_nonneg μ hT.toMeasurePreserving hg
    rw [Measure.restrict_eq_self_of_ae_mem hp] at h
    exact (hneg.not_ge h).elim
  · exact ae_iff.mpr (ae_eq_univ.mp hf)

/-- Upper pointwise ergodic bound, using a countable sequence of
strictly negative perturbations of the centered observable. -/
theorem ae_eventually_birkhoffSum_div_lt
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, (∫ y, g y ∂μ) < a →
      ∀ᶠ n : ℕ in atTop, birkhoffSum T g n x / n < a := by
  let I := ∫ y, g y ∂μ
  obtain ⟨ε, -, hε, hlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he (j : ℕ) : ∀ᵐ x ∂μ, ∃ m : ℕ, ∀ n,
      birkhoffSum T (g - fun _ => I + ε j) n x ≤ (m : ℝ) := by
    apply ae_bddAbove_birkhoffSum_of_integral_neg hT (hg.sub (integrable_const _))
    rw [integral_sub' hg (integrable_const _)]
    simpa [I] using hε j
  filter_upwards [ae_all_iff.mpr he] with x hx
  intro a ha
  have hgap : 0 < a - I := sub_pos.mpr ha
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hgap)).exists
  have hgap' : 0 < a - (I + ε j) := by linarith
  obtain ⟨m, hm⟩ := hx j
  have hm' : ∀ᶠ n : ℕ in atTop, (m : ℝ) < (a - (I + ε j)) * n :=
    (Tendsto.const_mul_atTop hgap' tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  filter_upwards [hm', eventually_gt_atTop 0] with n hn hn'
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hn')).2
  have hsum := hm n
  rw [birkhoffSum_sub_apply, birkhoffSum_const, Pi.smul_apply, nsmul_eq_mul] at hsum
  linarith

/-- Pointwise ergodic theorem for real integrable observables on an
ergodic probability space. No invertibility is needed. -/
theorem ae_tendsto_birkhoffSum_div
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => birkhoffSum T g n x / n)
      atTop (𝓝 (∫ y, g y ∂μ)) := by
  filter_upwards [ae_eventually_birkhoffSum_div_lt hT hg,
    ae_eventually_birkhoffSum_div_lt hT hg.neg] with x hx hx'
  refine tendsto_order.2 ⟨?_, hx⟩
  intro a ha
  have hn : (∫ y, (-g) y ∂μ) < -a := by
    simpa [integral_neg] using neg_lt_neg ha
  filter_upwards [hx' (-a) hn] with n hn'
  simpa only [birkhoffSum_neg_apply, neg_div, neg_lt_neg_iff] using hn'

/-- A single integrable orbit term grows sublinearly, by subtracting
averages along the two orbits starting at x and T x. -/
theorem ae_tendsto_orbit_div
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hg : Integrable g μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => g (T^[n] x) / n) atTop (𝓝 0) := by
  have ht := ae_tendsto_birkhoffSum_div hT hg
  filter_upwards [ht, hT.quasiMeasurePreserving.ae ht] with x hx hTx
  have hd := (hTx.sub hx).add (tendsto_const_div_atTop_nhds_zero_nat (g x))
  simpa only [← sub_div, ← add_div, birkhoffSum_apply_sub_birkhoffSum,
    sub_add_cancel, sub_self, zero_add] using hd

end CriticalAMO
