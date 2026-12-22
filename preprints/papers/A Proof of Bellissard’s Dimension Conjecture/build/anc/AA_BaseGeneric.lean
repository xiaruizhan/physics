module

public import AA_EmpiricalCompact
public import AA_Birkhoff
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated

/-! # Weak genericity from countably many block tests

Only finite unions of a countable basis are needed. Their frequencies
give the Portmanteau open-set bound; Birkhoff controls them all on one
set of full measure. Eventual agreement for each individual test is
enough to transfer this property across different completions.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set
open scoped Topology

variable {B ι Y : Type*} [MeasurableSpace B] {ν : Measure B} {D : ι → Set B}
  {b c : ℕ → B} {T : B → B}

def basisUnion (D : ι → Set B) (s : Finset ι) : Set B := ⋃ i ∈ s, D i

def BasisFrequencies (ν : Measure B) (D : ι → Set B) (b : ℕ → B) : Prop :=
  ∀ s : Finset ι, Tendsto
    (fun N => (∑ i ∈ Finset.range N, (basisUnion D s).indicator (1 : B → ℝ) (b i)) / N)
    atTop (𝓝 (ν.real (basisUnion D s)))

def WeakAverages [TopologicalSpace B] (ν : Measure B) (b : ℕ → B) : Prop :=
  ∀ F : B → ℝ, Continuous F → (∃ C : ℝ, ∀ z, |F z| ≤ C) →
    Tendsto (fun N => (∑ i ∈ Finset.range N, F (b i)) / N) atTop (𝓝 (∫ z, F z ∂ν))

theorem measurableSet_basisUnion (hm : ∀ i, MeasurableSet (D i)) (s : Finset ι) :
    MeasurableSet (basisUnion D s) :=
  s.finite_toSet.measurableSet_biUnion fun i _ => hm i

/-- Birkhoff is applied only to a countable family of finite-union indicators. -/
theorem ae_basisFrequencies [Countable ι] [IsProbabilityMeasure ν] (hT : Ergodic T ν)
    (hm : ∀ i, MeasurableSet (D i)) :
    ∀ᵐ x ∂ν, BasisFrequencies ν D (fun n => T^[n] x) := by
  unfold BasisFrequencies
  refine ae_all_iff.mpr fun s => ?_
  have hS := measurableSet_basisUnion hm s
  have hi : Integrable ((basisUnion D s).indicator (1 : B → ℝ)) ν :=
    (integrable_const _).indicator hS
  have ht := ae_tendsto_birkhoffSum_div hT hi
  rw [integral_indicator_one hS] at ht
  exact ht

/-- Each basis test may have its own finite exceptional prefix. -/
theorem BasisFrequencies.congr (h : BasisFrequencies ν D b)
    (he : ∀ i, ∀ᶠ n in atTop, b n ∈ D i ↔ c n ∈ D i) :
    BasisFrequencies ν D c := by
  intro s
  let F := (basisUnion D s).indicator (1 : B → ℝ)
  have hev : ∀ᶠ n in atTop, ∀ i ∈ s, b n ∈ D i ↔ c n ∈ D i :=
    (eventually_all_finset s).mpr fun i _ => he i
  have ht : Tendsto (fun n => F (c n) - F (b n)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn
    have hmem : b n ∈ basisUnion D s ↔ c n ∈ basisUnion D s := by
      simp only [basisUnion, mem_iUnion]
      exact exists_congr fun i => exists_congr fun hi => hn i hi
    by_cases hb : b n ∈ basisUnion D s
    · simp [F, hb, hmem.mp hb]
    · simp [F, hb, mt hmem.mpr hb]
  have hlim := (h s).add ht.cesaro
  rw [add_zero] at hlim
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  change (∑ i ∈ Finset.range N, F (b i)) / N +
    (N : ℝ)⁻¹ * (∑ i ∈ Finset.range N, (F (c i) - F (b i))) =
      (∑ i ∈ Finset.range N, F (c i)) / N
  rw [Finset.sum_sub_distrib, ← div_eq_inv_mul, ← add_div, add_sub_cancel]

/-- The genericity event is measurable, including after a measurable
choice of a completion of a future path. -/
theorem measurableSet_basisFrequencies [Countable ι] [MeasurableSpace Y]
    (hm : ∀ i, MeasurableSet (D i)) {a : Y → ℕ → B} (ha : ∀ i, Measurable (fun y => a y i)) :
    MeasurableSet {y | BasisFrequencies ν D (a y)} := by
  simp only [BasisFrequencies, ofPred_forall]
  refine MeasurableSet.iInter fun s => measurableSet_tendsto _ (fun N => ?_)
  exact (Finset.measurable_sum _ fun i _ =>
    (measurable_one.indicator (measurableSet_basisUnion hm s)).comp (ha i)).div_const _

variable [TopologicalSpace B] [OpensMeasurableSpace B] [Countable ι] [IsProbabilityMeasure ν]

/-- Convergence on all finite unions gives the Portmanteau lower
bound on every open set, by monotone exhaustion from within. -/
theorem BasisFrequencies.weakAverages (h : BasisFrequencies ν D b)
    (hm : ∀ i, MeasurableSet (D i))
    (hD : ∀ G : Set B, IsOpen G → ∀ x ∈ G, ∃ i, x ∈ D i ∧ D i ⊆ G) :
    WeakAverages ν b := by
  classical
  let p (i : ℕ) (_ : B) := b i
  have hp (i : ℕ) : AEMeasurable (p i) ν := aemeasurable_const
  let m := empiricalLaw ν p
  have hs (s : Finset ι) : Tendsto (fun N => (m N : Measure B) (basisUnion D s))
      atTop (𝓝 (ν (basisUnion D s))) := by
    let A := basisUnion D s
    have hA : MeasurableSet A := measurableSet_basisUnion hm s
    have h1 : ∃ C : ℝ, ∀ x, |A.indicator (1 : B → ℝ) x| ≤ C := by
      refine ⟨1, fun x => ?_⟩
      by_cases hx : x ∈ A <;> simp [hx]
    have ht : Tendsto (fun N => (m N : Measure B).real A) atTop (𝓝 (ν.real A)) := by
      refine ((h s).comp (tendsto_add_atTop_nat 1)).congr' (Eventually.of_forall fun N => ?_)
      dsimp only [Function.comp_apply, m]
      rw [← integral_indicator_one hA,
        integral_empiricalLaw hp N _ (measurable_one.indicator hA) h1]
      simp [p, A]
    have ht' := ENNReal.tendsto_ofReal ht
    rw [ofReal_measureReal (measure_ne_top _ _)] at ht'
    exact ht'.congr' (Eventually.of_forall fun _ => ofReal_measureReal (measure_ne_top _ _))
  have ht : Tendsto m atTop (𝓝 ν.toProbabilityMeasure) := by
    refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
    let V (s : Finset ι) := basisUnion D (s.filter (fun i => D i ⊆ G))
    have hsub (s) : V s ⊆ G := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      obtain ⟨h, hx⟩ := mem_iUnion.mp hi
      exact (Finset.mem_filter.mp h).2 hx
    have he : (⋃ s, V s) = G := by
      refine subset_antisymm (iUnion_subset hsub) fun x hx => ?_
      obtain ⟨i, hi, hiG⟩ := hD G hG x hx
      exact mem_iUnion.mpr ⟨{i}, mem_iUnion.mpr ⟨i, mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hiG⟩, hi⟩⟩⟩
    have hmono : Monotone V := by
      intro s t hst
      exact biUnion_subset_biUnion_left (Finset.filter_subset_filter _ hst)
    have hsup : ν G = ⨆ s, ν (V s) := by rw [← he, hmono.measure_iUnion]
    rw [show (ν.toProbabilityMeasure : Measure B) = ν from rfl, hsup]
    refine iSup_le fun s => ?_
    have hV : Tendsto (fun N => (m N : Measure B) (V s)) atTop (𝓝 (ν (V s))) := hs _
    exact hV.liminf_eq.symm.le.trans (liminf_le_liminf
      (Eventually.of_forall fun _ => measure_mono (hsub s)))
  intro F hF hb
  obtain ⟨C, hC⟩ := hb
  let f : BoundedContinuousFunction B ℝ := .mkOfBound ⟨F, hF⟩ (C + C)
    (fun x y => (dist_le_norm_add_norm (F x) (F y)).trans (add_le_add
      (by simpa only [Real.norm_eq_abs] using hC x) (by simpa only [Real.norm_eq_abs] using hC y)))
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f).congr'
    (Eventually.of_forall fun N => ?_)
  exact (integral_empiricalLaw hp N F hF.measurable ⟨C, hC⟩).trans (by simp [p])

/-- Push the measurable countable event through the future map.
Only afterwards quantify over all completions, which may be uncountable. -/
theorem ae_weakAverages_all_completions [MeasurableSpace Y] (hT : Ergodic T ν)
    (hm : ∀ i, MeasurableSet (D i))
    (hD : ∀ G : Set B, IsOpen G → ∀ x ∈ G, ∃ i, x ∈ D i ∧ D i ⊆ G)
    {π : B → Y} {e : Y → B} (hπ : Measurable π) (he : Measurable e)
    (hr : Function.RightInverse e π)
    (hsync : ∀ x y, π x = π y → ∀ i, ∀ᶠ n in atTop, T^[n] x ∈ D i ↔ T^[n] y ∈ D i) :
    ∀ᵐ y ∂ν.map π, ∀ x, π x = y → WeakAverages ν (fun n => T^[n] x) := by
  have hsel : ∀ᵐ y ∂ν.map π, BasisFrequencies ν D (fun n => T^[n] (e y)) := by
    have hmeas (n : ℕ) : Measurable (fun y => T^[n] (e y)) :=
      (hT.measurable.iterate n).comp he
    rw [ae_map_iff hπ.aemeasurable (measurableSet_basisFrequencies hm hmeas)]
    filter_upwards [ae_basisFrequencies hT hm] with x hx
    exact hx.congr (hsync x (e (π x)) (hr _).symm)
  filter_upwards [hsel] with y hy x hx
  exact (hy.congr (hsync (e y) x ((hr y).trans hx.symm))).weakAverages hm hD

end CriticalAMO
