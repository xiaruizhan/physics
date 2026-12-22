module
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Sets.VietorisTopology
@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

/-- Open covers are allowed to mix arbitrarily different diameters.
No nesting or separation hypothesis is imposed. -/
def openContent (d : ℝ) (K : Set ℝ) : ℝ≥0∞ :=
  ⨅ (U : ℕ → Set ℝ) (_ : ∀ i, IsOpen (U i)) (_ : K ⊆ ⋃ i, U i),
    ∑' i, ediam (U i) ^ d

theorem openContent_lt_iff {K : Set ℝ} {d : ℝ} {ε : ℝ≥0∞} :
    openContent d K < ε ↔ ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧
      K ⊆ ⋃ i, U i ∧ (∑' i, ediam (U i) ^ d) < ε := by
  simp only [openContent, iInf_lt_iff, exists_prop]

theorem openContent_mono {K L : Set ℝ} {d : ℝ} (h : K ⊆ L) :
    openContent d K ≤ openContent d L := by
  refine le_iInf fun U => le_iInf fun ho => le_iInf fun hl => ?_
  exact iInf_le_of_le U (iInf_le_of_le ho (iInf_le_of_le (h.trans hl) le_rfl))

private theorem enlarge_open {d : ℝ} (hd : 0 < d) (S : Set ℝ) (hS : ediam S ≤ 1)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ V : Set ℝ, IsOpen V ∧ S ⊆ V ∧ ediam V ^ d ≤ ediam S ^ d + η := by
  obtain ⟨r, -, hr, ht⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  have hsmall : ediam S ^ d < ediam S ^ d + η :=
    ENNReal.lt_add_right
      (ENNReal.rpow_ne_top_of_nonneg hd.le (hS.trans_lt ENNReal.one_lt_top).ne) hη.ne'
  have hlim : Tendsto (fun n => (ediam S + 2 * (r n : ℝ≥0∞)) ^ d)
      atTop (𝓝 (ediam S ^ d)) := by
    have hcast : Tendsto (fun n => (r n : ℝ≥0∞)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_coe.mpr ht
    have hh : Tendsto (fun n => ediam S + 2 * (r n : ℝ≥0∞)) atTop (𝓝 (ediam S)) := by
      simpa using (tendsto_const_nhds (x := ediam S)).add
        (ENNReal.Tendsto.const_mul (a := 2) hcast (Or.inr (by norm_num)))
    exact ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hh
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hsmall)).exists
  exact ⟨thickening (r n) S, isOpen_thickening, self_subset_thickening (hr n) S,
    (ENNReal.rpow_le_rpow (ediam_thickening_le (r n)) hd.le).trans hn.le⟩

theorem openContent_eq_zero_of_hausdorff_zero {d : ℝ} (hd : 0 < d) {K : Set ℝ}
    (h : μH[d] K = 0) : openContent d K = 0 := by
  rw [Measure.hausdorffMeasure_apply] at h
  by_contra hn
  let ε := openContent d K
  obtain ⟨η, hη, hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hn).ne' ℕ
  have hlt := (le_iSup₂ (1 : ℝ≥0∞) zero_lt_one).trans_lt
    (h.trans_lt (ENNReal.half_pos hn))
  simp only [iInf_lt_iff] at hlt
  obtain ⟨S, hcov, hS, hcost⟩ := hlt
  have hc : (∑' i, ediam (S i) ^ d) < ε / 2 := by
    convert hcost using 1
    apply tsum_congr
    intro i
    rcases (S i).eq_empty_or_nonempty with he | he
    · simp [he, hd]
    · simp [he]
  choose V ho hs hv using fun i => enlarge_open hd (S i) (hS i) (hη i)
  suffices openContent d K < ε from (lt_irrefl _) this
  refine openContent_lt_iff.mpr ⟨V, ho, hcov.trans (iUnion_mono hs), ?_⟩
  exact (tsum_le_tsum (fun i => hv i)).trans_lt (by
    rw [tsum_add]
    exact (ENNReal.add_lt_add hc hsum).trans_eq (ENNReal.add_halves ε))

theorem hausdorff_zero_iff_openContent_zero {d : ℝ} (hd : 0 < d) (K : Set ℝ) :
    μH[d] K = 0 ↔ openContent d K = 0 := by
  refine ⟨openContent_eq_zero_of_hausdorff_zero hd, fun h => ?_⟩
  rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun r hr => le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  have hrpow : 0 < r ^ d := (ENNReal.zero_rpow_of_pos hd).symm.trans_lt
    (ENNReal.rpow_lt_rpow hr hd)
  obtain ⟨U, -, hcov, hu⟩ := openContent_lt_iff.mp (h.trans_lt (lt_min hε hrpow))
  refine iInf₂_le_of_le U hcov (iInf_le_of_le (fun i =>
    (ENNReal.rpow_le_rpow_iff hd).mp ((le_tsum (fun j => ediam (U j) ^ d) i).trans
      (lt_min_iff.mp hu).2.le)) ?_)
  apply le_trans _ (lt_min_iff.mp hu).1.le
  exact tsum_le_tsum (fun i => iSup_le fun _ => le_rfl)

variable {X : Type*} [MeasurableSpace X] {K : X → Set ℝ}
  (hk : ∀ x, IsCompact (K x))
  (hm : ∀ U : Set ℝ, IsOpen U → MeasurableSet {x | K x ⊆ U})

include hk hm

/-- A countable subfamily suffices on the space of compact sets, even though
the open covers used to define the content are not a countable family. -/
theorem measurable_openContent (d : ℝ) :
    Measurable (fun x => openContent d (K x)) := by
  apply measurable_of_Iio
  intro ε
  let C := {U : ℕ → Set ℝ // (∀ n, IsOpen (U n)) ∧ (∑' n, ediam (U n) ^ d) < ε}
  let V : C → Set ℝ := fun U => ⋃ n, U.val n
  have ho (U : C) : IsOpen (V U) := isOpen_iUnion U.property.1
  let W : C → Set (Compacts ℝ) := fun U => {L | (L : Set ℝ) ⊆ V U}
  let F : X → Compacts ℝ := fun x => ⟨K x, hk x⟩
  obtain ⟨s, hs, he⟩ := isOpen_iUnion_countable W
    (fun U => Compacts.isOpen_subsets_of_isOpen (ho U))
  have heq : (fun x => openContent d (K x)) ⁻¹' Iio ε = F ⁻¹' (⋃ U, W U) := by
    ext x
    change openContent d (K x) < ε ↔ F x ∈ ⋃ U, W U
    rw [openContent_lt_iff, mem_iUnion]
    exact ⟨fun ⟨U, hU, hcov, hcost⟩ => ⟨⟨U, hU, hcost⟩, hcov⟩,
      fun ⟨U, h⟩ => ⟨U.val, U.property.1, h, U.property.2⟩⟩
  rw [heq, ← he, preimage_iUnion₂]
  exact MeasurableSet.biUnion hs (fun U _ => hm (V U) (ho U))

/-- Borel measurability of the Hausdorff dimension, from open-cover tests only. -/
theorem measurable_dimH_of_open_tests : Measurable (fun x => dimH (K x)) := by
  obtain ⟨s, hs, hd, h0, ht⟩ := ENNReal.exists_countable_dense_no_zero_top
  have hfin {r : ℝ≥0∞} (hr : r ∈ s) : (r.toNNReal : ℝ≥0∞) = r :=
    ENNReal.coe_toNNReal (fun e => ht (e ▸ hr))
  have hpos {r : ℝ≥0∞} (hr : r ∈ s) : 0 < (r.toNNReal : ℝ) := by
    rw [NNReal.coe_pos, ← ENNReal.coe_pos, hfin hr]
    exact pos_iff_ne_zero.mpr (fun e => h0 (e ▸ hr))
  apply measurable_of_Iio
  intro t
  have heq : (fun x => dimH (K x)) ⁻¹' Iio t =
      ⋃ r ∈ s ∩ Iio t, {x | openContent r.toNNReal (K x) = 0} := by
    ext x
    simp only [mem_preimage, mem_Iio, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      obtain ⟨r, hr, hxr, hrt⟩ := hd.exists_between h
      exact ⟨r, ⟨hr, hrt⟩, openContent_eq_zero_of_hausdorff_zero (hpos hr)
        (hausdorffMeasure_of_dimH_lt (hxr.trans_eq (hfin hr).symm))⟩
    · rintro ⟨r, ⟨hr, hrt⟩, hz⟩
      have hμ := (hausdorff_zero_iff_openContent_zero (hpos hr) (K x)).mpr hz
      exact (dimH_le_of_hausdorffMeasure_ne_top (hμ.trans_ne ENNReal.zero_ne_top)).trans_lt
        ((hfin hr).trans_lt hrt)
  rw [heq]
  exact MeasurableSet.biUnion (hs.mono inter_subset_left) fun r _ =>
    (measurable_openContent hk hm r.toNNReal) (measurableSet_singleton 0)

end CriticalAMO
