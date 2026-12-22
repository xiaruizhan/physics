module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! # From local transverse increments to the entropy integral (MovingStrips §2)

The index type may be empty or uncountable, and no measurable selection
of near-minimizing pairs is used. The truncation level itself is an
extra competitor, so the real infimum is always taken over a nonempty
set. The limit of the envelopes can be infinite.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Filter MeasureTheory
open scoped Topology NNReal ENNReal

/-- Each admissible pair has a marked center, an increment bounded below
and a nonnegative error such as the maximum of two local diameters. -/
structure LowerEnvelope (Ω I : Type*) where
  w : I → Ω
  g : I → ℝ
  r : I → ℝ
  B : ℝ
  lower : ∀ i, -B ≤ g i
  radius : ∀ i, 0 ≤ r i

namespace LowerEnvelope
variable {Ω I : Type*} [PseudoMetricSpace Ω] (D : LowerEnvelope Ω I)

def arm (M : ℕ) (p : Ω) : Option I → ℝ
  | none => M
  | some i => D.g i + D.B + M * (dist p (D.w i) + D.r i)

/-- The truncated lower envelope at integer scale M. -/
def L (M : ℕ) (p : Ω) : ℝ := ⨅ i, D.arm M p i

omit [PseudoMetricSpace Ω] in
private theorem cost_nonneg (i : I) : 0 ≤ D.g i + D.B :=
  neg_le_iff_add_nonneg.mp (D.lower i)

private theorem arm_nonneg (M : ℕ) (p : Ω) : ∀ i, 0 ≤ D.arm M p i := by
  rintro (_ | i)
  · exact Nat.cast_nonneg _
  · exact add_nonneg (D.cost_nonneg i) (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg dist_nonneg (D.radius i)))

theorem nonneg (M : ℕ) (p : Ω) : 0 ≤ D.L M p :=
  le_ciInf (D.arm_nonneg M p)

private theorem bddBelow (M : ℕ) (p : Ω) : BddBelow (Set.range (D.arm M p)) :=
  ⟨0, Set.forall_mem_range.mpr (D.arm_nonneg M p)⟩

theorem le_cap (M : ℕ) (p : Ω) : D.L M p ≤ M :=
  ciInf_le (D.bddBelow M p) none

theorem le_sample (M : ℕ) (p : Ω) (i : I) :
    D.L M p ≤ D.g i + D.B + M * (dist p (D.w i) + D.r i) :=
  ciInf_le (D.bddBelow M p) (some i)

theorem monotone : Monotone D.L := by
  intro M N h p
  refine le_ciInf ?_
  rintro (_ | i)
  · exact (D.le_cap M p).trans (Nat.cast_le.mpr h)
  · exact (D.le_sample M p i).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h)
        (add_nonneg dist_nonneg (D.radius i))) _)

private theorem sub_le (M : ℕ) (p q : Ω) :
    D.L M p - D.L M q ≤ M * dist p q := by
  rw [sub_le_iff_le_add', ← sub_le_iff_le_add]
  refine le_ciInf ?_
  rintro (_ | i)
  · exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).trans (D.le_cap M p)
  · change D.L M p - M * dist p q ≤ D.g i + D.B + M * (dist q (D.w i) + D.r i)
    have ht := mul_le_mul_of_nonneg_left (dist_triangle p q (D.w i))
      (Nat.cast_nonneg M : (0:ℝ) ≤ M)
    linarith only [ht, D.le_sample M p i]

theorem lipschitz (M : ℕ) : LipschitzWith M (D.L M) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  rw [Real.dist_eq, NNReal.coe_natCast, abs_sub_le_iff]
  exact ⟨D.sub_le M p q, by rw [dist_comm p q]; exact D.sub_le M q p⟩

theorem continuous (M : ℕ) : Continuous (D.L M) :=
  (D.lipschitz M).continuous

/-- The sequential form of (S2). There is no ambient topology on I. -/
def LocalLimit (p : Ω) (t : ℝ) : Prop :=
  ∀ j : ℕ → I, Tendsto (D.w ∘ j) atTop (𝓝 p) →
    Tendsto (D.r ∘ j) atTop (𝓝 0) → Tendsto (D.g ∘ j) atTop (𝓝 t)

/-- Below any threshold strictly smaller than the limiting cost,
all sufficiently close pairs are excluded. -/
theorem small_penalty {p : Ω} {a t : ℝ}
    (ht : D.LocalLimit p t) (ha : a < t + D.B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i, dist p (D.w i) + D.r i < ε → a ≤ D.g i + D.B := by
  let d := fun i => dist p (D.w i) + D.r i
  have hg : Tendsto D.g (comap d (𝓝 0)) (𝓝 t) := by
    rw [tendsto_iff_seq_tendsto]
    intro j hj
    have hd := tendsto_comap_iff.mp hj
    apply ht j
    · rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
      rw [dist_comm]
      exact le_add_of_nonneg_right (D.radius _)
    · exact squeeze_zero (fun n => D.radius _) (fun _ => le_add_of_nonneg_left dist_nonneg) hd
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp
    (eventually_comap.mp ((hg.add_const D.B).eventually (le_mem_nhds ha)))
  refine ⟨ε, hε, fun i hi => h (y := d i) ?_ i rfl⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ d i from
    add_nonneg dist_nonneg (D.radius i))]
  exact hi

/-- A real-valued lower limit statement that also allows divergence
to positive infinity when there are no pairs close to p. -/
theorem eventually_le {p : Ω} {a t : ℝ} (ht : D.LocalLimit p t) (ha : a < t + D.B) :
    ∀ᶠ M : ℕ in atTop, a ≤ D.L M p := by
  obtain ⟨ε, hε, h⟩ := D.small_penalty ht ha
  have hM : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hM.eventually (eventually_ge_atTop a),
    (hM.atTop_mul_const hε).eventually (eventually_ge_atTop a)] with M h₁ h₂
  refine le_ciInf ?_
  rintro (_ | i)
  · exact h₁
  · rcases lt_or_ge (dist p (D.w i) + D.r i) ε with hi | hi
    · exact (h i hi).trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg dist_nonneg (D.radius i))))
    · exact h₂.trans ((mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (D.cost_nonneg i)))

/-- Use extended nonnegative reals until the integral budget has been
applied. A real supremum of an unbounded sequence would be incorrect. -/
def limit (p : Ω) : ℝ≥0∞ := ⨆ M, ENNReal.ofReal (D.L M p)

theorem tendsto (p : Ω) :
    Tendsto (fun M => ENNReal.ofReal (D.L M p)) atTop (𝓝 (D.limit p)) :=
  tendsto_atTop_iSup (fun _ _ h => ENNReal.ofReal_le_ofReal (D.monotone h p))

theorem le_limit {p : Ω} {t : ℝ} (ht : D.LocalLimit p t) :
    ENNReal.ofReal (t + D.B) ≤ D.limit p := by
  by_cases h : D.limit p = ∞
  · exact h ▸ le_top
  apply (ENNReal.ofReal_le_iff_le_toReal h).mpr
  refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
  obtain ⟨M, hM⟩ := (D.eventually_le ht ha).exists
  exact (ENNReal.ofReal_le_iff_le_toReal h).mp
    ((ENNReal.ofReal_le_ofReal hM).trans (le_iSup (fun m => ENNReal.ofReal (D.L m p)) M))

/-- A finite envelope limit forces the existence of approximating pairs.
Otherwise the sequential hypothesis would hold for arbitrarily large
values, contradicting the lower bound just proved. -/
theorem exists_sequence {p : Ω} (hp : D.limit p ≠ ∞) :
    ∃ j : ℕ → I, Tendsto (D.w ∘ j) atTop (𝓝 p) ∧ Tendsto (D.r ∘ j) atTop (𝓝 0) := by
  by_contra h
  have ht : D.LocalLimit p ((D.limit p).toReal + 1 - D.B) :=
    fun j hj hr => False.elim (h ⟨j, hj, hr⟩)
  have he := (ENNReal.ofReal_le_iff_le_toReal hp).mp (D.le_limit ht)
  linarith

/-- At every finite point the lower estimate is exact: use one sequence
of pairs and first pass to its limit with M held fixed. -/
theorem limit_eq {p : Ω} {t : ℝ} (ht : D.LocalLimit p t) (hp : D.limit p ≠ ∞) :
    (D.limit p).toReal = t + D.B := by
  obtain ⟨j, hw, hr⟩ := D.exists_sequence hp
  have hM (M : ℕ) : D.L M p ≤ t + D.B := by
    have hd := (tendsto_const_nhds (x := p)).dist hw
    have h := ((ht j hw hr).add_const D.B).add ((hd.add hr).const_mul (M : ℝ))
    rw [dist_self, zero_add, mul_zero, add_zero] at h
    exact ge_of_tendsto' h (fun n => D.le_sample M p (j n))
  refine le_antisymm ?_ ((ENNReal.ofReal_le_iff_le_toReal hp).mp (D.le_limit ht))
  apply ENNReal.toReal_le_of_le_ofReal ((D.nonneg 0 p).trans (hM 0))
  exact iSup_le fun M => ENNReal.ofReal_le_ofReal (hM M)

variable [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω}

theorem measurable_limit : Measurable D.limit :=
  Measurable.iSup fun M => (D.continuous M).measurable.ennreal_ofReal

theorem integrable [IsFiniteMeasure μ] (M : ℕ) : Integrable (D.L M) μ :=
  integrable_of_le_of_le (D.continuous M).aestronglyMeasurable
    (Eventually.of_forall (D.nonneg M)) (Eventually.of_forall (D.le_cap M))
    (integrable_const 0) (integrable_const (M : ℝ))

/-- Monotone convergence does not require any a priori integrability of
the proposed one-step rate. -/
theorem lintegral_limit [IsFiniteMeasure μ] {K : ℝ}
    (hK : ∀ M, (∫ p, D.L M p ∂μ) ≤ K) :
    (∫⁻ p, D.limit p ∂μ) ≤ ENNReal.ofReal K := by
  unfold limit
  rw [lintegral_iSup (f := fun M p => ENNReal.ofReal (D.L M p))
    (fun M => (D.continuous M).measurable.ennreal_ofReal)
    (fun _ _ h p => ENNReal.ofReal_le_ofReal (D.monotone h p))]
  refine iSup_le fun M => ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (D.integrable M)
    (Eventually.of_forall (D.nonneg M))]
  exact ENNReal.ofReal_le_ofReal (hK M)

variable {t : Ω → ℝ}

/-- Uniform integral bounds eliminate the nonaccumulation set up to a
null set. No regularity of the chosen pointwise rate is assumed. -/
theorem ae_limit_eq [IsFiniteMeasure μ] {K : ℝ}
    (hlim : ∀ᵐ p ∂μ, D.LocalLimit p (t p))
    (hK : ∀ M, (∫ p, D.L M p ∂μ) ≤ K) :
    ∀ᵐ p ∂μ, (D.limit p).toReal = t p + D.B := by
  have hf := ae_lt_top D.measurable_limit
    ((D.lintegral_limit hK).trans_lt ENNReal.ofReal_lt_top).ne
  filter_upwards [hlim, hf] with p hp hfin
  exact D.limit_eq hp hfin.ne

/-- The positive part has a finite integral even before a lower bound
on the limiting rate is known. The sequential hypothesis alone need
not imply measurability if admissible pairs do not accumulate at p. -/
theorem positive_part [IsFiniteMeasure μ] {K : ℝ} (ht : AEMeasurable t μ)
    (hlim : ∀ᵐ p ∂μ, D.LocalLimit p (t p))
    (hK : ∀ M, (∫ p, D.L M p ∂μ) ≤ K) :
    Integrable (fun p => max (t p + D.B) 0) μ ∧
      (∫ p, max (t p + D.B) 0 ∂μ) ≤ K := by
  let f := fun p => max (t p + D.B) 0
  have hnn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun _ => le_max_right _ _
  have hn : 0 ≤ K := (integral_nonneg (D.nonneg 0)).trans (hK 0)
  have hle : (∫⁻ p, ENNReal.ofReal (f p) ∂μ) ≤ ENNReal.ofReal K := by
    refine le_trans (lintegral_mono_ae ?_) (D.lintegral_limit hK)
    filter_upwards [hlim] with p hp
    rw [show f p = max (t p + D.B) 0 from rfl, ENNReal.ofReal_max, ENNReal.ofReal_zero]
    exact max_le (D.le_limit hp) bot_le
  have hf : Integrable f μ :=
    ⟨((ht.add aemeasurable_const).max aemeasurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnn).mpr (hle.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hf hnn] at hle
  exact ⟨hf, (ENNReal.ofReal_le_ofReal_iff hn).mp hle⟩

/-- (S3). A separate lower bound on t controls its negative part;
it need not equal the lower bound on the sampled increments. -/
theorem integral_budget [IsProbabilityMeasure μ] {s H c : ℝ} (hs : 0 < s)
    (ht : AEMeasurable t μ) (hlow : ∀ᵐ p ∂μ, c ≤ t p)
    (hlim : ∀ᵐ p ∂μ, D.LocalLimit p (t p))
    (hK : ∀ M, (∫ p, D.L M p ∂μ) ≤ H / s + D.B) :
    Integrable t μ ∧ s * (∫ p, t p ∂μ) ≤ H := by
  obtain ⟨hf, hle⟩ := D.positive_part ht hlim hK
  let u := fun p => max (t p + D.B) 0 - D.B
  have hu : Integrable u μ := hf.sub (integrable_const _)
  have htu : t ≤ᵐ[μ] u := Eventually.of_forall fun p =>
    le_sub_iff_add_le.mpr (le_max_left _ _)
  have hi := integrable_of_le_of_le ht.aestronglyMeasurable hlow htu (integrable_const c) hu
  refine ⟨hi, (le_div_iff₀' hs).mp ((integral_mono_ae hi hu htu).trans ?_)⟩
  unfold u
  rw [integral_sub hf (integrable_const _), integral_const, probReal_univ, one_smul]
  exact sub_le_iff_le_add.mpr hle

/-- Strong form of (S3): the a.e. lower bound and a.e. measurability
of t follow from the local limits and the uniform integral budget. -/
theorem integral_budget_of_local_limit [IsProbabilityMeasure μ] {s H : ℝ} (hs : 0 < s)
    (hlim : ∀ᵐ p ∂μ, D.LocalLimit p (t p))
    (hK : ∀ M, (∫ p, D.L M p ∂μ) ≤ H / s + D.B) :
    Integrable t μ ∧ s * (∫ p, t p ∂μ) ≤ H := by
  have he := D.ae_limit_eq hlim hK
  refine D.integral_budget (c := -D.B) hs ?_ ?_ hlim hK
  · refine (D.measurable_limit.ennreal_toReal.sub
      (measurable_const (a := D.B))).aemeasurable.congr ?_
    filter_upwards [he] with p hp
    exact sub_eq_iff_eq_add.mpr hp
  · filter_upwards [he] with p hp
    rw [neg_le_iff_add_nonneg, ← hp]
    exact ENNReal.toReal_nonneg

end LowerEnvelope
end CriticalAMO
