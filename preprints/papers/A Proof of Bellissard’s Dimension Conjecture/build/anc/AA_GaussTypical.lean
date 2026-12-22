module

public import AA_GaussDynamics
public import AA_TwoSidedGeneric

/-! # Typical base tests for a.e. Lebesgue frequency -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open MeasureTheory Filter Set Real TwoSided
open scoped Topology

def ratios (x : ℝ) (i : ℕ) : ℝ := step^[i] x

def digitPath (x : ℝ) (i : ℕ) : ℕ := digit (ratios x i)

def pathLaw : Measure (ℕ → ℕ) := law.map digitPath

def Typical (x : ℝ) : Prop :=
  (∀ i, ratios x i ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ratios x i) ∧
    0 < digitPath x i ∧ (ratios x i)⁻¹ = digitPath x i + ratios x (i+1)) ∧
  TypicalDigitTails (digitPath x) ∧
  Tendsto (fun N => log (LabelLattice.Q (ratios x) N) / N) atTop (𝓝 χ)

theorem measurable_digitPath : Measurable digitPath :=
  .of_eval fun i => measurable_digit.comp (measurable_step.iterate i)

theorem digitPath_step : Function.Semiconj digitPath step TwoSided.next := by
  intro x
  funext i
  simp only [TwoSided.next, digitPath, ratios, Function.iterate_succ_apply]

instance : IsProbabilityMeasure pathLaw := by unfold pathLaw; infer_instance

theorem ergodic_pathLaw : Ergodic TwoSided.next pathLaw := by
  have hp : MeasurePreserving digitPath law pathLaw := ⟨measurable_digitPath, rfl⟩
  exact hp.ergodic_of_ergodic_semiconj ergodic_step (.of_eval fun _ =>
    measurable_pi_apply _) digitPath_step

theorem ratios_mem {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) (i : ℕ) :
    ratios x i ∈ Ioo (0 : ℝ) 1 ∧ Irrational (ratios x i) := by
  induction i with
  | zero => exact ⟨hx, hi⟩
  | succ i ih =>
    unfold ratios
    rw [Function.iterate_succ_apply']
    exact step_mem ih.1 ih.2

theorem ratio_eq (x : ℝ) (i : ℕ) : (ratios x i)⁻¹ = digitPath x i + ratios x (i+1) := by
  simp only [digitPath, ratios, Function.iterate_succ_apply', step, add_sub_cancel]

/-- The countably simultaneous digit-tail bound and logarithmic
growth for the actual Gauss orbit, transferred to Lebesgue measure. -/
theorem ae_typical : ∀ᵐ x ∂frequencies, Typical x := by
  apply frequencies_ac.ae_le
  filter_upwards [ae_mem, ae_irrational,
    ae_typicalDigitTails ergodic_step measurable_digit integrable_log_digit,
    ae_tendsto_birkhoffSum_div ergodic_step integrable_log_inv] with x hx hi ht hl
  refine ⟨fun i => ?_, ht, hl.congr' (Eventually.of_forall fun N => ?_)⟩
  · obtain ⟨h1, h2⟩ := ratios_mem hx hi i
    exact ⟨h1, h2, digit_pos h1, ratio_eq x i⟩
  · have hne (i) : (ratios x i)⁻¹ ≠ 0 := (inv_pos.mpr (ratios_mem hx hi i).1.1).ne'
    simp only [LabelLattice.Q, Real.log_prod (s := Finset.range N) (fun i _ => hne i)]
    rfl

/-- Any ergodic two-sided extension of the digit law has the required
genericity on every completion of a Lebesgue-typical frequency. -/
theorem ae_typical_all_pasts {ν : Measure (ℤ → ℕ)} [IsProbabilityMeasure ν]
    (hν : Ergodic TwoSided.shift ν) (hπ : ν.map future = pathLaw) :
    ∀ᵐ x ∂frequencies, Typical x ∧
      ∀ ω, future ω = digitPath x → WeakAverages ν (fun i => TwoSided.shift^[i] ω) := by
  have hw := ae_weakAverages_all_pasts hν
  rw [hπ] at hw
  exact ae_typical.and (frequencies_ac.ae_le (ae_of_ae_map measurable_digitPath.aemeasurable hw))

end CriticalAMO.Gauss
