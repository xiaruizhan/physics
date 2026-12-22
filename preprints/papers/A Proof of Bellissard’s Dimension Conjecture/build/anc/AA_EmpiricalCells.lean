module

public import AA_WordEntropy
public import AA_EntropyRate
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Tactic.Linarith

/-! # From an empirical weak limit to finite code tables -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set
open scoped Topology

variable {X Ω U : Type*} [MeasurableSpace X] [PseudoMetricSpace Ω]
  [mΩ : MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {σ : Measure X} {μ : Measure Ω} {p : ℕ → X → Ω} {n : ℕ → ℕ}
  {S : Set Ω} {T : Ω → Ω} {J : ℕ} {Q : Ω → Fin J}

private theorem exists_cell_majorant [IsFiniteMeasure μ]
    (hbd : μ (frontier S) = 0) {r : ℝ} (hr : μ.real S < r) :
    ∃ F : Ω → ℝ, Continuous F ∧ (∀ z, 0 ≤ F z ∧ F z ≤ 1) ∧
      (∀ z ∈ S, F z = 1) ∧ (∫ z, F z ∂μ) < r := by
  have hcl : μ (closure S) = μ S := by
    refine le_antisymm ?_ (measure_mono subset_closure)
    rw [closure_eq_self_union_frontier]
    exact (measure_union_le _ _).trans_eq (by rw [hbd, add_zero])
  have hlim := tendsto_integral_thickenedIndicator_of_isClosed μ
    (F := closure S) isClosed_closure (δs := fun n => (1 : ℝ) / (n + 1))
    (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : μ.real (closure S) < r := by simpa [Measure.real_def, hcl] using hr
  obtain ⟨j, hj⟩ := (hlim.eventually (gt_mem_nhds hc)).exists
  have hδ : 0 < (1 : ℝ) / (j + 1) := Nat.one_div_pos_of_nat
  let u := thickenedIndicator hδ (closure S)
  refine ⟨fun z => (u z : ℝ), NNReal.continuous_coe.comp u.continuous,
    fun z => ⟨(u z).val_nonneg, ?_⟩, fun z hz => ?_, hj⟩
  · exact NNReal.coe_le_coe.mpr (thickenedIndicator_le_one hδ (closure S) z)
  · simp only [u, thickenedIndicator_one hδ (closure S) (subset_closure hz), NNReal.coe_one]

omit [PseudoMetricSpace Ω] [OpensMeasurableSpace Ω] in
private theorem empirical_mono [IsFiniteMeasure σ] (hp : ∀ i, AEMeasurable (p i) σ)
    (f g : Ω → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ x, |f x| ≤ 1) (hg1 : ∀ x, |g x| ≤ 1) (hle : ∀ x, f x ≤ g x) (N : ℕ) :
    (∑ i ∈ Finset.range N, ∫ x, f (p i x) ∂σ) / N ≤
      (∑ i ∈ Finset.range N, ∫ x, g (p i x) ∂σ) / N := by
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg N)
  refine integral_mono ?_ ?_ (fun x => hle (p i x))
  · exact .of_bound (hf.comp_aemeasurable (hp i)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hf1 (p i x))
  · exact .of_bound (hg.comp_aemeasurable (hp i)).aestronglyMeasurable 1
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hg1 (p i x))

/-- Portmanteau for the empirical functionals, without requiring that
the original observations be measurable everywhere. -/
theorem EmpiricalLimit.tendsto_indicator [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (h : EmpiricalLimit σ p n μ) (hp : ∀ i, AEMeasurable (p i) σ)
    (hS : MeasurableSet S) (hbd : μ (frontier S) = 0) :
    Tendsto (fun j => (∑ i ∈ Finset.range (n j),
      ∫ x, S.indicator (1 : Ω → ℝ) (p i x) ∂σ) / n j) atTop (𝓝 (μ.real S)) := by
  let g := S.indicator (1 : Ω → ℝ)
  have hg : Measurable g := measurable_one.indicator hS
  have hg1 : ∀ x, |g x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ S <;> simp [g, hx]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨F, hFc, hF1, hF, hFa⟩ := exists_cell_majorant
      (S := Sᶜ) (μ := μ) (by rw [frontier_compl, hbd])
      (r := 1 - a) (by rw [probReal_compl_eq_one_sub hS]; linarith)
    let f : Ω → ℝ := fun z => 1 - F z
    have hfc : Continuous f := continuous_const.sub hFc
    have hf1 : ∀ z, |f z| ≤ 1 := fun z => by
      rw [abs_of_nonneg (show 0 ≤ f z from sub_nonneg.mpr (hF1 z).2)]
      exact sub_le_self _ (hF1 z).1
    have hfg (z : Ω) : f z ≤ g z := by
      by_cases hz : z ∈ S
      · simpa only [g, indicator_of_mem hz, Pi.one_apply, f] using sub_le_self 1 (hF1 z).1
      · simp [g, f, hz, hF z hz]
    have hi : Integrable F μ := .of_bound hFc.aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (hF1 z).1]; exact (hF1 z).2)
    have ha' : a < ∫ z, f z ∂μ := by
      dsimp [f]
      rw [integral_sub (integrable_const 1) hi, integral_const, probReal_univ, one_smul]
      linarith
    filter_upwards [(h f hfc ⟨1, hf1⟩).eventually (lt_mem_nhds ha')] with j hj
    exact hj.trans_le (empirical_mono hp f g hfc.measurable hg hf1 hg1 hfg (n j))
  · obtain ⟨F, hFc, hF1, hF, hFb⟩ := exists_cell_majorant hbd hb
    have hf1 : ∀ z, |F z| ≤ 1 := fun z => by
      rw [abs_of_nonneg (hF1 z).1]
      exact (hF1 z).2
    have hgf (z : Ω) : g z ≤ F z := by
      by_cases hz : z ∈ S
      · simp [g, hz, hF z hz]
      · simpa only [g, indicator_of_notMem hz] using (hF1 z).1
    filter_upwards [(h F hFc ⟨1, hf1⟩).eventually (gt_mem_nhds hFb)] with j hj
    exact (empirical_mono hp g F hg hFc.measurable hg1 hf1 hgf (n j)).trans_lt hj

/-- Every finite joint table at continuity cells is determined by
the original weak empirical limit. There is no additional subsequence. -/
theorem EmpiricalLimit.tendsto_empiricalBlockLaw [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
    (h : EmpiricalLimit σ p n μ) (hp : ∀ i, AEMeasurable (p i) σ)
    (hT : Measurable T) (hQ : ∀ a, MeasurableSet {z | Q z = a})
    {C : Ω → U} {b : ℕ → U} {Y : ℕ → X → Fin J}
    (hC : ∀ u, MeasurableSet {z | C z = u}) (hY : ∀ i v, MeasurableSet {x | Y i x = v})
    (hbase : ∀ i, ∀ᵐ x ∂σ, C (p i x) = b i)
    (hcode : ∀ i, ∀ᵐ x ∂σ, ∀ l : ℕ, Y (i + l) x = Q (T^[l] (p i x)))
    (k : ℕ) (hbd : ∀ u v, μ (frontier ({z | C z = u} ∩ {z | forwardWord T Q k z = v})) = 0) :
    ∀ u v, Tendsto (fun j => empiricalBlockLaw σ Y b (n j) k u v) atTop
      (𝓝 (μ.real ({z | C z = u} ∩ {z | forwardWord T Q k z = v}))) := by
  classical
  intro u v
  have hcell := (hC u).inter (measurableSet_forwardWord hT hQ k v)
  refine (h.tendsto_indicator hp hcell (hbd u v)).congr' (Eventually.of_forall fun j => ?_)
  unfold empiricalBlockLaw
  refine congrArg (fun z : ℝ => z / n j) (Finset.sum_congr rfl fun i _ => ?_)
  have hw : ∀ᵐ x ∂σ, codeWindow Y i k x = forwardWord T Q k (p i x) :=
    (hcode i).mono fun _ hx => funext fun l => hx l.val
  by_cases hu : u = b i
  · rw [ite_eq_left hu, windowLaw, ← integral_indicator_one (measurableSet_codeWindow hY i k v)]
    refine integral_congr_ae ?_
    filter_upwards [hbase i, hw] with x hx hwx
    simp [Set.indicator, hx, hu, hwx]
  · rw [ite_eq_right hu, ← integral_zero X ℝ]
    refine integral_congr_ae ?_
    filter_upwards [hbase i] with x hx
    simp [Set.indicator, hx, Ne.symm hu]

omit [OpensMeasurableSpace Ω] in
theorem frontier_inter_null {A B : Set Ω}
    (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) :
    μ (frontier (A ∩ B)) = 0 :=
  measure_mono_null (frontier_inter_subset A B)
    (measure_union_null (measure_mono_null inter_subset_left hA)
      (measure_mono_null inter_subset_right hB))

omit [OpensMeasurableSpace Ω] in
/-- Almost-everywhere continuity is enough to pull continuity cells back. -/
theorem frontier_preimage_null (hT : MeasurePreserving T μ μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt T x) (hS : μ (frontier S) = 0) :
    μ (frontier (T ⁻¹' S)) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem]
  have hpre := measure_eq_zero_iff_ae_notMem.mp (hT.quasiMeasurePreserving.preimage_null hS)
  filter_upwards [hcont, hpre] with x hxc hx
  change T x ∈ (frontier S)ᶜ at hx
  change x ∈ (frontier (T ⁻¹' S))ᶜ
  rw [compl_frontier_eq_union_interior] at hx ⊢
  simp only [mem_union, mem_interior_iff_mem_nhds] at hx ⊢
  rw [← preimage_compl]
  exact hx.imp (fun h => hxc.preimage_mem_nhds h) (fun h => hxc.preimage_mem_nhds h)

omit [OpensMeasurableSpace Ω] in
/-- Finite words inherit the null boundaries of the single-symbol code
when the dynamics is almost everywhere continuous. -/
theorem frontier_forwardWord_null (hT : MeasurePreserving T μ μ)
    (hcont : ∀ᵐ x ∂μ, ContinuousAt T x)
    (hQ : ∀ a, μ (frontier {z | Q z = a}) = 0) (k : ℕ) (v : Fin k → Fin J) :
    μ (frontier {z | forwardWord T Q k z = v}) = 0 := by
  have hiter (a : Fin J) (n : ℕ) : μ (frontier (T^[n] ⁻¹' {x | Q x = a})) = 0 := by
    induction n with
    | zero => exact hQ a
    | succ n ih =>
      rw [Function.iterate_succ, preimage_comp]
      exact frontier_preimage_null hT hcont ih
  let A (i : Fin k) := T^[i.val] ⁻¹' {x | Q x = v i}
  have hfin (s : Finset (Fin k)) : μ (frontier (⋂ i ∈ s, A i)) = 0 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s _ ih =>
      rw [Finset.set_biInter_insert]
      exact frontier_inter_null (hiter (v i) i.val) ih
  have he : {z | forwardWord T Q k z = v} = ⋂ i ∈ (Finset.univ : Finset (Fin k)), A i := by
    ext x
    simp [A, forwardWord, funext_iff]
  rw [he]
  exact hfin _

end CriticalAMO
