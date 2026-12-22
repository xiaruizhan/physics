module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Support

/-! # An explicit Frostman measure on a compact subset of the real line

Take the Lebesgue–Stieltjes measure of the Hausdorff content of left
sections. This avoids a measurable choice of Frostman measures.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped NNReal ENNReal MeasureTheory Topology

namespace LineContent

variable {K : Set ℝ} {s : ℝ} (hs : 0 < s)

def content (hs : 0 < s) : OuterMeasure ℝ :=
  OuterMeasure.ofFunction (fun U => ediam U ^ s) (by simp [hs])

theorem le_cost (A : Set ℝ) : content hs A ≤ ediam A ^ s :=
  OuterMeasure.ofFunction_le _

theorem finite (hk : IsCompact K) : content hs K ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hs.le
    hk.isBounded.ediam_ne_top) (le_cost hs K)

theorem zero_of_content_zero (hz : content hs K = 0) : μH[s] K = 0 := by
  rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
  refine iSup₂_le fun ρ hρ => le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_
  have hr : 0 < ρ ^ s := (ENNReal.zero_rpow_of_pos hs).symm.trans_lt
    (ENNReal.rpow_lt_rpow hρ hs)
  have hc := hz.trans_lt (lt_min hε hr)
  simp only [content, OuterMeasure.ofFunction_apply, iInf_lt_iff] at hc
  obtain ⟨U, hu, ht⟩ := hc
  refine iInf₂_le_of_le U hu (iInf_le_of_le (fun n =>
    (ENNReal.rpow_le_rpow_iff hs).mp ((le_tsum (fun j => ediam (U j) ^ s) n).trans
      (lt_min_iff.mp ht).2.le)) ?_)
  apply le_trans _ (lt_min_iff.mp ht).1.le
  exact tsum_le_tsum fun _ => iSup_le fun _ => le_rfl

theorem pos (hd : ENNReal.ofReal s < dimH K) : 0 < content hs K := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hm := zero_of_content_zero hs hz
  let d := s.toNNReal
  have hd' : (d : ℝ≥0∞) < dimH K := hd
  have htop := hausdorffMeasure_of_lt_dimH hd'
  have he : (d : ℝ) = s := Real.coe_toNNReal _ hs.le
  rw [he, hm] at htop
  exact ENNReal.zero_ne_top htop

def left (hs : 0 < s) (K : Set ℝ) (x : ℝ) : ℝ :=
  (content hs (K ∩ Iic x)).toReal

variable (hk : IsCompact K)
include hk

theorem left_mono : Monotone (left hs K) := by
  intro x y hxy
  exact ENNReal.toReal_mono (finite hs (hk.inter_right isClosed_Iic))
    (measure_mono (inter_subset_inter_right K (Iic_subset_Iic.mpr hxy)))

theorem increment (x y : ℝ) :
    left hs K y - left hs K x ≤ (ENNReal.ofReal (y - x) ^ s).toReal := by
  have hsub : K ∩ Iic y ⊆ (K ∩ Iic x) ∪ Ioc x y := by
    intro z hz
    rcases le_or_gt z x with h|h
    · exact Or.inl ⟨hz.1, h⟩
    · exact Or.inr ⟨h, hz.2⟩
  have hle : content hs (K ∩ Iic y) ≤ content hs (K ∩ Iic x) +
      ENNReal.ofReal (y-x) ^ s := by
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
    rw [← Real.ediam_Ioc]
    exact le_cost _ _
  have hf := finite hs (hk.inter_right (isClosed_Iic (a := x)))
  have hg : ENNReal.ofReal (y-x) ^ s ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top
  rw [sub_le_iff_le_add', left, left, ← ENNReal.toReal_add hf hg]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf,hg⟩) hle

theorem left_continuous : Continuous (left hs K) := by
  have hdiff (x y : ℝ) :
      dist (left hs K y) (left hs K x) ≤ dist y x ^ s := by
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (left_mono hs hk h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr h)] using
        increment hs hk x y
    · rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (sub_nonneg.mpr (left_mono hs hk h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      simpa only [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr h)] using
        increment hs hk y x
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ => dist y x ^ s) (𝓝 x) (𝓝 0) := by
    simpa [Real.zero_rpow hs.ne'] using
      ((tendsto_id (α := ℝ) (x := 𝓝 x)).dist
        (tendsto_const_nhds (x := x)) |>.rpow_const (Or.inr hs.le))
  exact squeeze_zero (fun y => dist_nonneg) (fun y => hdiff x y) hlim

def distribution (hs : 0 < s) (hk : IsCompact K) : StieltjesFunction ℝ where
  toFun := left hs K
  mono' := left_mono hs hk
  right_continuous' _ := (left_continuous hs hk).continuousWithinAt

theorem measure_interval (a b : ℝ) :
    (distribution hs hk).measure (Icc a b) ≤ ENNReal.ofReal (b-a) ^ s := by
  have hc : Continuous (distribution hs hk) := left_continuous hs hk
  rw [StieltjesFunction.measure_Icc, (hc.continuousWithinAt
    (s := Iic a) (x := a)).leftLim_eq]
  exact (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofReal_ne_top)).mpr (increment hs hk a b)

theorem supported : ∀ᵐ x ∂(distribution hs hk).measure, x ∈ K := by
  let ν := (distribution hs hk).measure
  have hν : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  filter_upwards [hν] with x hx
  by_contra hxK
  obtain ⟨a,b,⟨ha,hb⟩,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hk.isClosed.isOpen_compl.mem_nhds hxK)
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have he : K ∩ Iic c = K ∩ Iic a := by
    refine Subset.antisymm ?_ (inter_subset_inter_right K
      (Iic_subset_Iic.mpr (ha.trans hc).le))
    intro y hy
    refine ⟨hy.1, le_of_not_gt fun hlt => ?_⟩
    exact h ⟨hlt, lt_of_le_of_lt hy.2 hcb⟩ hy.1
  have hp : 0 < (distribution hs hk).measure (Ioc a c) :=
    (Measure.mem_support_iff_forall x).mp hx _ (Ioc_mem_nhds ha hc)
  rw [StieltjesFunction.measure_Ioc] at hp
  change 0 < ENNReal.ofReal (left hs K c - left hs K a) at hp
  simp [left, he] at hp

theorem total : (distribution hs hk).measure univ = content hs K := by
  obtain ⟨l, hl⟩ := hk.bddBelow
  obtain ⟨a, ha⟩ := exists_lt l
  obtain ⟨b, hb⟩ := hk.bddAbove
  have h₁ : K ∩ Iic a = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hx => (ha.trans_le (hl hx.1)).not_ge hx.2
  have h₂ : K ∩ Iic b = K := inter_eq_left.mpr fun _ hx => hb hx
  have he : (distribution hs hk).measure univ =
      (distribution hs hk).measure (Ioc a b) := by
    apply measure_congr
    filter_upwards [supported hs hk] with x hx
    exact iff_of_true (mem_univ x) (show x ∈ Ioc a b from ⟨ha.trans_le (hl hx), hb hx⟩)
  rw [he, StieltjesFunction.measure_Ioc]
  change ENNReal.ofReal (left hs K b - left hs K a) = content hs K
  rw [left, left, h₂, h₁, measure_empty, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (finite hs hk)]

end LineContent

/-- An interval Frostman estimate on the real line, with all constants and
the support condition included. -/
def FrostmanLaw (K : Set ℝ) (s : ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ K) ∧
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a b : ℝ, μ (Icc a b) ≤ C * ENNReal.ofReal (b-a) ^ s

open LineContent in
theorem exists_frostmanLaw {K : Set ℝ} {s : ℝ} (hk : IsCompact K) (hs : 0 < s)
    (hd : ENNReal.ofReal s < dimH K) : ∃ μ, FrostmanLaw K s μ := by
  let m := content hs K
  have hm : m ≠ 0 := (pos hs hd).ne'
  let ν := (distribution hs hk).measure
  refine ⟨m⁻¹ • ν, ⟨?_⟩, ?_, m⁻¹, ENNReal.inv_ne_top.mpr hm, ?_⟩
  · rw [smul_apply, smul_eq_mul, show ν univ = m from total hs hk,
      ENNReal.inv_mul_cancel hm (finite hs hk)]
  · rw [ae_iff, smul_apply, smul_eq_mul, show ν {x | x ∉ K} = 0 from
      ae_iff.mp (supported hs hk), mul_zero]
  · intro a b
    rw [smul_apply, smul_eq_mul]
    exact mul_le_mul_right (measure_interval hs hk a b) _
end CriticalAMO
