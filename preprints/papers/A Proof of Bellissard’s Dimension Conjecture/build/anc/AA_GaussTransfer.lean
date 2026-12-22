module

public import AA_GaussDyadic
public import AA_Threshold
import Mathlib.Tactic.Linarith

/-! # Full-spectrum transfer at arbitrarily small predecessors

This is the terminal implication (Q12) → Bellissard. The required
comparison is for the whole Hausdorff dimension, not for an auxiliary
measure, and is not assumed to hold at any fixed finite prefix.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open Set Filter MeasureTheory Real
open scoped ENNReal Topology

def spectrumDim (α : ℝ) := (dimension α).toReal

theorem dimension_ne_top (α : ℝ) : dimension α ≠ ∞ :=
  ((dimH_mono (subset_univ (energies α))).trans_eq Real.dimH_univ).trans_lt
    ENNReal.one_lt_top |>.ne

/-- The value on exceptional points with an unbounded range of averages
is immaterial. The countable supremum is Borel even there. -/
def sqrtCost (α : ℝ) : ℝ :=
  max 1 (⨆ n : ℕ, (∑ i ∈ Finset.range n, sqrt (digitPath α i : ℝ)) / (n:ℝ))

theorem one_le_sqrtCost (α : ℝ) : 1 ≤ sqrtCost α := le_max_left _ _

theorem measurable_sqrtCost : Measurable sqrtCost := by
  apply Measurable.max measurable_const
  apply Measurable.iSup
  intro n
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact (measurable_cast_digit.comp (measurable_step.iterate i)).sqrt

theorem SqrtDigitBound.cost {α : ℝ} (hα : SqrtDigitBound α) (n : ℕ) :
    (∑ i ∈ Finset.range n, sqrt (digitPath α i : ℝ)) ≤ sqrtCost α * n := by
  obtain ⟨C,hC,hu⟩ := hα
  let f (m : ℕ) := (∑ i ∈ Finset.range m, sqrt (digitPath α i : ℝ)) / (m : ℝ)
  have hb : BddAbove (range f) := by
    refine ⟨C,?_⟩
    rintro _ ⟨m,rfl⟩
    rcases m.eq_zero_or_pos with rfl|hp
    · simpa [f] using hC.le
    exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr (hu m)
  rcases n.eq_zero_or_pos with rfl|hp
  · simp
  exact (div_le_iff₀ (Nat.cast_pos.mpr hp)).mp ((le_ciSup hb n).trans (le_max_right _ _))

theorem ae_sqrtCost : ∀ᵐ α ∂frequencies, ∀ n : ℕ,
    (∑ i ∈ Finset.range n, sqrt (digitPath α i : ℝ)) ≤ sqrtCost α * n :=
  ae_sqrtDigitBound.mono (fun _ h => h.cost)

theorem ae_all_tails {Good : ℝ → Prop} (hg : ∀ᵐ α ∂frequencies, Good α) :
    ∀ᵐ α ∂frequencies, ∀ i : ℕ, Good (step^[i] α) :=
  frequencies_ac.ae_le (ae_all_iff.mpr fun i =>
    (measurePreserving_step.iterate i).quasiMeasurePreserving.ae (law_ac.ae_le hg))

/-- Full-spectrum transfer at times with a small preceding frequency.
The threshold can depend on the source, cost cutoff and requested
accuracy. It must work along that source at *all* eligible times. -/
def FullTransfer (K : ℝ → ℝ) (Good : ℝ → Prop) : Prop :=
  ∀ᵐ ω ∂frequencies, ∀ M : ℝ, 1 ≤ M → ∀ ε : ℝ, 0 < ε →
    ∃ H : ℝ, 0 < H ∧ ∀ i : ℕ, step^[i] ω < H →
      K (step^[i+1] ω) ≤ M → Good (step^[i+1] ω) →
        spectrumDim (step^[i+1] ω) ≤ Real.exp ε * spectrumDim ω

/-- The level set may depend on the dimension threshold, but it must
be fixed before applying the simultaneous return theorem. -/
private theorem positive_truncation {s : ℝ} (K : ℝ → ℝ)
    (hs : 0 < frequencies {x | ENNReal.ofReal s < dimension x}) :
    ∃ M : ℝ, 1 ≤ M ∧ 0 < frequencies {x | ENNReal.ofReal s < dimension x ∧ K x ≤ M} := by
  by_contra! hn
  let S (n : ℕ) := {x | ENNReal.ofReal s < dimension x ∧ K x ≤ (n:ℝ)+1}
  have hS : ∀ n, frequencies (S n) = 0 := fun n => nonpos_iff_eq_zero.mp
    (hn _ (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  refine hs.ne' (measure_mono_null ?_ (measure_iUnion_null hS))
  intro x hx
  obtain ⟨n,h⟩ := exists_nat_gt (K x)
  exact mem_iUnion.mpr ⟨n,hx,h.le.trans (le_add_of_nonneg_right zero_le_one)⟩

theorem bellissard_of_fullTransfer {K : ℝ → ℝ} {Good : ℝ → Prop}
    (hK : Measurable K) (hg : ∀ᵐ α ∂frequencies, Good α) (ht : FullTransfer K Good) :
    Bellissard := by
  apply bellissard_iff_threshold.mpr
  intro s hs
  by_cases hsmall : ∀ᵐ α ∂frequencies, dimension α ≤ ENNReal.ofReal s
  · exact Or.inl hsmall
  right
  have hbig : 0 < frequencies {x | ENNReal.ofReal s < dimension x} := by
    simpa only [ae_iff,not_le,pos_iff_ne_zero] using hsmall
  obtain ⟨M,hM,hm⟩ := positive_truncation K hbig
  have hmeas : MeasurableSet {x | ENNReal.ofReal s < dimension x ∧ K x ≤ M} :=
    (measurableSet_lt measurable_const measurable_dimension).inter
      (measurableSet_le hK measurable_const)
  filter_upwards [ht,ae_all_tails hg,ae_small_returns hmeas hm] with ω hω hG hr
  have hl (ε : ℝ) (he : 0 < ε) : s ≤ Real.exp ε * spectrumDim ω := by
    obtain ⟨H,hH,htr⟩ := hω M hM ε he
    obtain ⟨B,hB⟩ := exists_nat_one_div_lt hH
    obtain ⟨i,_,hi,hd,hk⟩ := hr (B+1) (Nat.succ_pos _) 0
    rw [Nat.cast_add_one] at hi
    have hd' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (dimension_ne_top _)).mpr hd
    rw [ENNReal.toReal_ofReal hs.le] at hd'
    exact hd'.le.trans (htr i (hi.trans hB) hk (hG _))
  obtain ⟨u,_,hu,hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have he := (Real.continuous_exp.continuousAt.tendsto.comp hlim).mul_const (spectrumDim ω)
  rw [Real.exp_zero,one_mul] at he
  have hle : s ≤ spectrumDim ω := ge_of_tendsto he (Eventually.of_forall fun i => hl _ (hu i))
  exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal (dimension_ne_top _))

theorem bellissard_of_Q12 {Good : ℝ → Prop}
    (hg : ∀ᵐ α ∂frequencies, Good α) (ht : FullTransfer sqrtCost Good) : Bellissard :=
  bellissard_of_fullTransfer measurable_sqrtCost hg ht


end CriticalAMO.Gauss
