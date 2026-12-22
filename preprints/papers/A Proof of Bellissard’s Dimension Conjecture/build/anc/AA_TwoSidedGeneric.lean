module

public import AA_BaseGeneric
public import AA_GridBudget
public import AA_LabelLattice

/-! # Genericity for every past of almost every one-sided digit path -/

@[expose] public section
noncomputable section
namespace CriticalAMO.TwoSided
open MeasureTheory Filter Set
open scoped Topology

variable {A : Type*}

def shift (x : ℤ → A) (i : ℤ) := x (i+1)
def future (x : ℤ → A) (i : ℕ) := x i
def extend (y : ℕ → A) (i : ℤ) := y i.toNat
def next (y : ℕ → A) (i : ℕ) := y (i+1)

abbrev Pattern (A : Type*) := Σ s : Finset ℤ, s → A

def cylinder (w : Pattern A) : Set (ℤ → A) :=
  {x | ∀ i : w.1, x i = w.2 i}

variable [MeasurableSpace A] {ν : Measure (ℤ → A)}

theorem measurable_future : Measurable (future (A := A)) :=
  .of_eval fun _ => measurable_pi_apply _

theorem measurable_extend : Measurable (extend (A := A)) :=
  .of_eval fun _ => measurable_pi_apply _

omit [MeasurableSpace A] in
theorem future_extend : Function.RightInverse (extend (A := A)) future := by
  intro y
  funext i
  simp [extend, future]

omit [MeasurableSpace A] in
theorem future_shift : Function.Semiconj (future (A := A)) shift next := by
  intro x
  funext i
  simp [future, shift, next]

theorem ergodic_next (h : Ergodic shift ν) : Ergodic next (ν.map future) := by
  have hp : MeasurePreserving future ν (ν.map future) := ⟨measurable_future, rfl⟩
  exact hp.ergodic_of_ergodic_semiconj h (.of_eval fun _ => measurable_pi_apply _) future_shift

omit [MeasurableSpace A] in
theorem shift_apply (x : ℤ → A) (n : ℕ) (i : ℤ) :
    (shift^[n] x) i = x (i+n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', shift, ih]
    congr 1
    omega

omit [MeasurableSpace A] in
/-- After finitely many shifts, every fixed finite set of observed
coordinates lies in the common future. -/
theorem eventually_cylinder (x y : ℤ → A) (h : future x = future y) (w : Pattern A) :
    ∀ᶠ n in atTop, shift^[n] x ∈ cylinder w ↔ shift^[n] y ∈ cylinder w := by
  have he : ∀ᶠ n in atTop, ∀ i : w.1, (shift^[n] x) i = (shift^[n] y) i := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (-i.val).toNat] with n hn
    have h0 : 0 ≤ i.val + (n : ℤ) := by omega
    have heq := congrFun h (i.val + n).toNat
    simpa only [future, Int.toNat_of_nonneg h0, shift_apply] using heq
  filter_upwards [he] with n hn
  exact forall_congr' fun i => by rw [hn i]

theorem measurableSet_cylinder [MeasurableSingletonClass A] (w : Pattern A) :
    MeasurableSet (cylinder w) := by
  simp only [cylinder, ofPred_forall]
  refine MeasurableSet.iInter fun i => ?_
  change MeasurableSet ((fun x : ℤ → A => x i) ⁻¹' {w.2 i})
  exact (measurable_pi_apply i.val) (measurableSet_singleton (w.2 i))

omit [MeasurableSpace A] in
theorem exists_cylinder_subset [TopologicalSpace A] (G : Set (ℤ → A)) (hG : IsOpen G)
    (x : ℤ → A) (hx : x ∈ G) : ∃ w : Pattern A, x ∈ cylinder w ∧ cylinder w ⊆ G := by
  obtain ⟨s, U, hu, hsub⟩ := isOpen_pi_iff.mp hG x hx
  refine ⟨⟨s, fun i => x i⟩, fun _ => rfl, fun y hy => hsub fun i hi => ?_⟩
  have he : y i = x i := hy ⟨i, hi⟩
  rw [he]
  exact (hu i hi).2

/-- The exceptional set depends only on the one-sided path, not on
the chosen past, height, or starting law in a fiber. -/
theorem ae_weakAverages_all_pasts [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A]
    [Countable A] [IsProbabilityMeasure ν] (h : Ergodic shift ν) :
    ∀ᵐ y ∂ν.map future, ∀ x, future x = y → WeakAverages ν (fun i => shift^[i] x) :=
  ae_weakAverages_all_completions h measurableSet_cylinder exists_cylinder_subset
    measurable_future measurable_extend future_extend eventually_cylinder

/-- The same one-sided law controls the tail costs of every
mesh-dependent alphabet factor, for an arbitrary past. -/
theorem ae_typicalDigitTails_all_pasts [IsProbabilityMeasure ν] (h : Ergodic shift ν)
    {digit : (ℕ → A) → ℕ} (hd : Measurable digit)
    (hi : Integrable (fun y => Real.log (1 + (digit y : ℝ))) (ν.map future)) :
    ∀ᵐ y ∂ν.map future, ∀ x, future x = y →
      TypicalDigitTails (fun i => digit (future (shift^[i] x))) := by
  filter_upwards [ae_typicalDigitTails (ergodic_next h) hd hi] with y hy x hx
  have he (i : ℕ) : future (shift^[i] x) = next^[i] y :=
    ((future_shift.iterate_right i) x).trans (congrArg (next^[i]) hx)
  simpa only [he] using hy

/-- One conull set for the weak averages, the digit-tail rates, and
any one additional integrable observable of the future path. -/
theorem ae_base_tests_all_pasts [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Countable A]
    [IsProbabilityMeasure ν] (h : Ergodic shift ν) {digit : (ℕ → A) → ℕ}
    (hd : Measurable digit)
    (hi : Integrable (fun y => Real.log (1 + (digit y : ℝ))) (ν.map future))
    {g : (ℕ → A) → ℝ} (hg : Integrable g (ν.map future)) :
    ∀ᵐ y ∂ν.map future, ∀ x, future x = y →
      WeakAverages ν (fun i => shift^[i] x) ∧
      TypicalDigitTails (fun i => digit (future (shift^[i] x))) ∧
      Tendsto (fun N => (∑ i ∈ Finset.range N, g (future (shift^[i] x))) / N)
        atTop (𝓝 (∫ z, g z ∂ν.map future)) := by
  filter_upwards [ae_weakAverages_all_pasts h, ae_typicalDigitTails_all_pasts h hd hi,
    ae_tendsto_birkhoffSum_div (ergodic_next h) hg] with y hy ht hg' x hx
  refine ⟨hy x hx, ht x hx, ?_⟩
  have he (i : ℕ) : future (shift^[i] x) = next^[i] y :=
    ((future_shift.iterate_right i) x).trans (congrArg (next^[i]) hx)
  simp_rw [he]
  exact hg'

/-- The three typicality inputs in (E4), with the logarithmic
expansion rate written for the actual product of inverse ratios. -/
theorem ae_label_tests_all_pasts [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [Countable A]
    [IsProbabilityMeasure ν] (h : Ergodic shift ν) {digit : (ℕ → A) → ℕ}
    (hd : Measurable digit)
    (hi : Integrable (fun y => Real.log (1 + (digit y : ℝ))) (ν.map future))
    {r : (ℕ → A) → ℝ} (hr : ∀ᵐ y ∂ν.map future, 0 < r y)
    (hg : Integrable (fun y => Real.log ((r y)⁻¹)) (ν.map future)) :
    ∀ᵐ y ∂ν.map future, ∀ x, future x = y →
      WeakAverages ν (fun i => shift^[i] x) ∧
      TypicalDigitTails (fun i => digit (future (shift^[i] x))) ∧
      Tendsto (fun N => Real.log (LabelLattice.Q (fun i => r (future (shift^[i] x))) N) / N)
        atTop (𝓝 (∫ z, Real.log ((r z)⁻¹) ∂ν.map future)) := by
  have hpos : ∀ᵐ y ∂ν.map future, ∀ i, 0 < r (next^[i] y) :=
    ae_all_iff.mpr fun i =>
      ((ergodic_next h).toMeasurePreserving.iterate i).quasiMeasurePreserving.ae hr
  filter_upwards [ae_base_tests_all_pasts h hd hi hg, hpos] with y hy hy' x hx
  obtain ⟨hw, ht, hlim⟩ := hy x hx
  refine ⟨hw, ht, hlim.congr' (Eventually.of_forall fun N => ?_)⟩
  have hne (i) : (r (future (shift^[i] x)))⁻¹ ≠ 0 := by
    rw [future_shift.iterate_right i x, hx]
    exact (inv_pos.mpr (hy' i)).ne'
  simp only [LabelLattice.Q, Real.log_prod (s := Finset.range N) (fun i _ => hne i)]

end CriticalAMO.TwoSided
