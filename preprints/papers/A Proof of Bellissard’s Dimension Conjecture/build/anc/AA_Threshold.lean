module

public import AA_Measurable
public import Mathlib.MeasureTheory.Function.EssSup

/-! # A two-sided threshold test for Bellissard's question -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal

/-- No measurable choice of a source frequency is needed: exceptional sets
at the source and target may both depend on the level. -/
theorem bellissard_iff_threshold :
    Bellissard ↔ ∀ s : ℝ, 0 < s →
      (∀ᵐ α ∂frequencies, dimension α ≤ ENNReal.ofReal s) ∨
      (∀ᵐ β ∂frequencies, ENNReal.ofReal s ≤ dimension β) := by
  constructor
  · rintro ⟨c, hc⟩ s -
    rcases le_total c (ENNReal.ofReal s) with h|h
    · exact Or.inl (hc.mono fun _ he => he.trans_le h)
    · exact Or.inr (hc.mono fun _ he => h.trans_eq he.symm)
  intro h
  let D := essSup dimension frequencies
  refine ⟨D, ?_⟩
  obtain ⟨S, hS, hD, h0, ht⟩ := ENNReal.exists_countable_dense_no_zero_top
  have hl : ∀ᵐ β ∂frequencies, ∀ r ∈ S, r < D → r ≤ dimension β := by
    rw [ae_ball_iff hS]
    intro r hr
    by_cases hrd : r < D
    · have hr0 : r ≠ 0 := fun e => h0 (e ▸ hr)
      have hrt : r ≠ ∞ := fun e => ht (e ▸ hr)
      have hh := h r.toReal (ENNReal.toReal_pos hr0 hrt)
      rw [ENNReal.ofReal_toReal hrt] at hh
      exact (hh.resolve_left (fun H => hrd.not_ge (essSup_le_of_ae_le _ H))).mono
        fun _ he _ => he
    · exact ae_of_all _ fun _ hf => (hrd hf).elim
  filter_upwards [hl, ENNReal.ae_le_essSup dimension] with β hb hu
  refine le_antisymm hu (le_of_not_gt fun hlt => ?_)
  obtain ⟨r, hr, hy, hrD⟩ := hD.exists_between hlt
  exact hy.not_ge (hb r hr hrD)

/-- A disproof must split the actual spectra on sets of strictly positive
Lebesgue measure. Two exceptional sequences of frequencies do not suffice. -/
theorem not_bellissard_iff_split :
    ¬Bellissard ↔ ∃ s : ℝ, 0 < s ∧
      0 < frequencies {α | ENNReal.ofReal s < dimension α} ∧
      0 < frequencies {β | dimension β < ENNReal.ofReal s} := by
  rw [bellissard_iff_threshold]
  simp only [not_forall, not_or, exists_prop, ae_iff, not_le, pos_iff_ne_zero]

end CriticalAMO
