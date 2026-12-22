module

public import AA_HarperFibers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reverse information averages and visits to grid boundaries

The upper estimate on the mass of a typical word needs only a lower
bound on its information. Nonnegativity of the information allows us to
discard an end segment without assuming an integrable maximal function.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Ω}
  {F : ℕ → Ω → ℝ} {f : Ω → ℝ}

/-- Length-n information read with decreasing conditioning lengths,
as in the conditional chain rule for (H4). -/
def reverseInfoSum (T : Ω → Ω) (F : ℕ → Ω → ℝ) (n : ℕ) (x : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, F (n - 1 - i) (T^[i] x)

/-- A one-sided version of the reverse triangular ergodic theorem.
For fixed M the first n−M terms dominate an ordinary orbit sum of
the infimum of the tail of the information functions. -/
theorem ae_eventually_lt_reverseInfoSum
    [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hm : ∀ j, AEMeasurable (F j) μ) (hf : Integrable f μ)
    (h0 : ∀ᵐ x ∂μ, ∀ j, 0 ≤ F j x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, ∀ a : ℝ, a < (∫ y, f y ∂μ) →
      ∀ᶠ n : ℕ in atTop, a * n < reverseInfoSum T F n x := by
  let L : ℕ → Ω → ℝ := fun M x => ⨅ j : ℕ, F (j + M) x
  have hmeas (M : ℕ) : AEStronglyMeasurable (L M) μ :=
    (AEMeasurable.iInf (fun j => hm (j + M))).aestronglyMeasurable
  have hlow (x : Ω) (hx : ∀ j, 0 ≤ F j x) (M j : ℕ) : L M x ≤ F (j + M) x := by
    refine ciInf_le ?_ j
    exact ⟨0, forall_mem_range.mpr (fun i => hx _)⟩
  have hle (x : Ω) (hx : ∀ j, 0 ≤ F j x)
      (ht : Tendsto (fun j => F j x) atTop (𝓝 (f x))) (M : ℕ) : L M x ≤ f x :=
    ge_of_tendsto' (ht.comp (tendsto_add_atTop_nat M)) (hlow x hx M)
  have hdom (M : ℕ) : ∀ᵐ x ∂μ, ‖L M x‖ ≤ f x := by
    filter_upwards [h0, hlim] with x hx ht
    have hn : 0 ≤ L M x := le_ciInf fun j => hx _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact hle x hx ht M
  have hconv : Tendsto (fun M => ∫ x, L M x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence f hmeas hf hdom ?_
    filter_upwards [h0, hlim] with x hx ht
    refine tendsto_order.2 ⟨?_, fun b hb => .of_forall fun M => (hle x hx ht M).trans_lt hb⟩
    intro a ha
    obtain ⟨b, hab, hbf⟩ := exists_between ha
    obtain ⟨N, hN⟩ := eventually_atTop.1 (ht.eventually (lt_mem_nhds hbf))
    filter_upwards [eventually_ge_atTop N] with M hM
    exact hab.trans_le (le_ciInf fun j => (hN (j + M) (by omega)).le)
  have hbir (M : ℕ) := ae_tendsto_birkhoffSum_div hT (hf.mono' (hmeas M) (hdom M))
  have horbit : ∀ᵐ x ∂μ, ∀ i j : ℕ, 0 ≤ F j (T^[i] x) :=
    ae_all_iff.mpr fun i => (hT.quasiMeasurePreserving.iterate i).ae h0
  filter_upwards [ae_all_iff.mpr hbir, horbit] with x hx hnonneg
  intro a ha
  obtain ⟨M, hM⟩ := (hconv.eventually (lt_mem_nhds ha)).exists
  obtain ⟨b, hab, hb⟩ := exists_between hM
  have hgap : ∀ᶠ j : ℕ in atTop, a * M < (b - a) * j :=
    (Tendsto.const_mul_atTop (sub_pos.mpr hab) tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hx M).eventually (lt_mem_nhds hb)).and (hgap.and (eventually_gt_atTop 0)))
  filter_upwards [eventually_ge_atTop (N + M)] with n hn
  obtain ⟨hj, hj', hj0⟩ := hN (n - M) (by omega)
  have hsum : a * n < birkhoffSum T (L M) (n - M) x := by
    have hmain := (lt_div_iff₀ (Nat.cast_pos.mpr hj0)).mp hj
    have he : ((n - M : ℕ) : ℝ) + M = n := by exact_mod_cast Nat.sub_add_cancel (by omega : M ≤ n)
    linarith [congrArg (a * ·) he]
  refine hsum.trans_le ?_
  unfold reverseInfoSum
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.sub_le n M)) (fun i _ _ => hnonneg i _))
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h := hlow _ (hnonneg i) M (n - 1 - i - M)
  rwa [Nat.sub_add_cancel (by omega : M ≤ n - 1 - i)] at h

/-- Full reverse triangular convergence in (H4) under an integrable
upper envelope. Apply the one-sided result to both F and B − F. -/
theorem ae_tendsto_reverseInfoSum_div
    [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    (hm : ∀ j, AEMeasurable (F j) μ) (hf : Integrable f μ)
    {B : Ω → ℝ} (hB : Integrable B μ)
    (hdom : ∀ᵐ x ∂μ, ∀ j, 0 ≤ F j x ∧ F j x ≤ B x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => reverseInfoSum T F n x / n)
      atTop (𝓝 (∫ y, f y ∂μ)) := by
  let G := fun j => B - F j
  have hG (j : ℕ) : AEMeasurable (G j) μ := hB.aemeasurable.sub (hm j)
  have hG0 : ∀ᵐ x ∂μ, ∀ j, 0 ≤ G j x := by
    filter_upwards [hdom] with x hx j
    exact sub_nonneg.mpr (hx j).2
  have hGlim : ∀ᵐ x ∂μ, Tendsto (fun j => G j x) atTop (𝓝 ((B - f) x)) := by
    filter_upwards [hlim] with x hx
    exact tendsto_const_nhds.sub hx
  have h0 := hdom.mono (fun x hx j => (hx j).1)
  filter_upwards [ae_eventually_lt_reverseInfoSum hT hm hf h0 hlim,
    ae_eventually_lt_reverseInfoSum hT hG (hB.sub hf) hG0 hGlim,
    ae_eventually_birkhoffSum_div_lt hT hB] with x hlow hhigh havg
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hlow a ha, eventually_gt_atTop 0] with n hn hn'
    exact (lt_div_iff₀ (Nat.cast_pos.mpr hn')).2 hn
  · intro a ha
    obtain ⟨b, hb, hba⟩ := exists_between ha
    let L := ∫ x, B x ∂μ
    have hsub : L - b < ∫ y, (B - f) y ∂μ := by
      rw [integral_sub' hB hf]
      exact sub_lt_sub_left hb L
    have hL : (∫ x, B x ∂μ) < L + (a - b) := lt_add_of_pos_right L (sub_pos.mpr hba)
    filter_upwards [hhigh _ hsub, havg _ hL, eventually_gt_atTop 0] with n hn he hn'
    have hnp : 0 < (n : ℝ) := Nat.cast_pos.mpr hn'
    have hid : reverseInfoSum T G n x = birkhoffSum T B n x - reverseInfoSum T F n x := by
      simp only [G, reverseInfoSum, Pi.sub_apply, Finset.sum_sub_distrib, birkhoffSum]
    rw [hid] at hn
    exact (div_lt_iff₀ hnp).mpr (by linarith [(div_lt_iff₀ hnp).mp he])

/-- The visits of the original orbit to a boundary neighborhood. -/
def boundaryVisits (T : Ω → Ω) (S : Set Ω) (n : ℕ) (x : Ω) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i : Fin n => T^[i.val] x ∈ S

/-- The number of boundary errors is eventually below any strictly
larger proportion than the measure of the boundary neighborhood. -/
theorem ae_boundaryVisits_lt
    [IsProbabilityMeasure μ] (hT : Ergodic T μ) {S : Set Ω} (hS : MeasurableSet S) :
    ∀ᵐ x ∂μ, ∀ τ : ℝ, μ.real S < τ →
      ∀ᶠ n : ℕ in atTop, ((boundaryVisits T S n x).card : ℝ) ≤ τ * n := by
  classical
  have hi : Integrable (S.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hS
  filter_upwards [ae_eventually_birkhoffSum_div_lt hT hi] with x hx
  intro τ hτ
  rw [integral_indicator_one hS] at hx
  filter_upwards [hx τ hτ, eventually_gt_atTop 0] with n hn hn'
  have he : birkhoffSum T (S.indicator (1 : Ω → ℝ)) n x =
      ((boundaryVisits T S n x).card : ℝ) := by
    rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range]
    simp only [boundaryVisits, Set.indicator, Pi.one_apply, Finset.sum_boole]
  rw [← he]
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn).le

variable {W Y X Z : Type*} [MeasurableSpace W] [MeasurableSpace Y]
  [EMetricSpace X] [PseudoMetricSpace Z]
  {ν : Measure W} {ρ : W → Measure Y} {ι : W → Y → Ω}
  {π : W → Y → X} {u : W → ℕ → Y → Z} {v : W → ℕ → X → Z} {h χ : ℝ}

/-- Input at a single grid. The word mass inequality is the one-sided
chain rule; no pointwise convergence of the word masses or orbit
frequency bound is part of this hypothesis. The index l selects
successively smaller one-step boundary neighborhoods. -/
def ConditionalGrid (μ : Measure Ω) (ν : Measure W) (ρ : W → Measure Y) (ι : W → Y → Ω)
    (T : Ω → Ω) (π : W → Y → X) (u : W → ℕ → Y → Z) (v : W → ℕ → X → Z)
    (J : ℕ) (H χ : ℝ) : Prop :=
  ∃ (q : W → ℕ → Z → Fin J) (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
      (S : ℕ → Set Ω) (δ : ℕ → ℝ),
    (∀ j, AEMeasurable (F j) μ) ∧ Integrable f μ ∧ (∫ x, f x ∂μ) = H ∧
    (∀ᵐ x ∂μ, ∀ j, 0 ≤ F j x) ∧
    (∀ᵐ x ∂μ, Tendsto (fun j => F j x) atTop (𝓝 (f x))) ∧
    (∀ l, 0 < δ l) ∧ (∀ l, MeasurableSet (S l)) ∧
    Tendsto (fun l => μ.real (S l)) atTop (𝓝 0) ∧
    ∀ᵐ w ∂ν,
      (∀ᵐ z ∂ρ w, ∀ᶠ n in atTop,
        ρ w {z' | orbitWord (u w) (q w) n z' = orbitWord (u w) (q w) n z} ≤
          ENNReal.ofReal (Real.exp (-reverseInfoSum T F n (ι w z)))) ∧
      (∀ l i z, T^[i] (ι w z) ∉ S l → ∀ y, dist (u w i z) y < 3 * δ l →
        q w i (u w i z) = q w i y) ∧
      ∀ l ε τ n, 0 < ε → 0 < τ → τ < 1 / 4 →
        MeasurableSet {z | OrbitGoodAt (ρ w) (π w) (u w) (v w) (q w)
          (fun n z => boundaryVisits T (S l) n (ι w z)) (H - ε) (χ + ε) τ (δ l) n z}

/-- Successively finer finite grids approximate the relative entropy. -/
def ConditionalGridInputs (μ : Measure Ω) (ν : Measure W) (ρ : W → Measure Y)
    (ι : W → Y → Ω) (T : Ω → Ω) (π : W → Y → X)
    (u : W → ℕ → Y → Z) (v : W → ℕ → X → Z) (h χ : ℝ) : Prop :=
  ∃ (J : ℕ → ℕ) (H : ℕ → ℝ), (∀ j, 0 < J j) ∧ Tendsto H atTop (𝓝 h) ∧
    ∀ j, ConditionalGrid μ ν ρ ι T π u v (J j) (H j) χ

/-- Combine a countable collection of grids before choosing the
tolerance on the fiber. The visits and the triangle bounds hold on
a single full-measure set for all the required precisions. -/
theorem ConditionalGridInputs.ae_orbitGridData
    [IsProbabilityMeasure μ] (hg : ConditionalGridInputs μ ν ρ ι T π u v h χ)
    (hT : Ergodic T μ) (hd : FiberDecomposition μ ν ρ ι) :
    ∀ᵐ w ∂ν, OrbitGridData (ρ w) (π w) (u w) (v w) h χ := by
  classical
  obtain ⟨J, H, hJ, hH, hgrid⟩ := hg
  unfold ConditionalGrid at hgrid
  choose q F f S δ hm hf he h0 hlim hδ hS hs hgeom using hgrid
  have hinfo (j : ℕ) :=
    hd.ae_fiber (ae_eventually_lt_reverseInfoSum hT (hm j) (hf j) (h0 j) (hlim j))
  have hvis (j l : ℕ) := hd.ae_fiber (ae_boundaryVisits_lt hT (hS j l))
  filter_upwards [ae_all_iff.mpr hgeom, ae_all_iff.mpr hinfo,
    ae_all_iff.mpr (fun j => ae_all_iff.mpr (hvis j))] with w hw hi hv
  refine ⟨J, H, hJ, hH, ?_⟩
  intro j ε τ hε hτ hτ'
  obtain ⟨l, hl⟩ := ((hs j).eventually (gt_mem_nhds hτ)).exists
  obtain ⟨hchain, hstable, hmeas⟩ := hw j
  let D := fun n z => boundaryVisits T (S j l) n (ι w z)
  refine ⟨q j w, D, δ j l, hδ j l, ?_, ?_, ?_, fun n => hmeas l ε τ n hε hτ hτ'⟩
  · intro n z i hi'
    exact hstable l i z (fun hx => hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  · filter_upwards [hv j l] with z hz
    exact hz τ hl
  · filter_upwards [hi j, hchain] with z hz hzc
    have hlt : H j - ε < (∫ y, f j y ∂μ) := by rw [he j]; linarith
    filter_upwards [hz _ hlt, hzc] with n hn hc
    refine hc.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    linarith

/-- The orbit-to-grid inputs follow on almost every conditional fiber
without assuming the conditional laws are invariant. -/
theorem IntegrableFiberData.ae_projection_of_conditionalGrids
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Ω → E →L[ℝ] E} {R K : Ω → ℝ}
    (hc : IntegrableFiberData μ ν ρ ι T A R K π v χ) (hχ : 0 ≤ χ)
    (htrack : ∀ᵐ w ∂ν, OrbitTracking (ρ w) (π w) (u w) (v w))
    (hgrids : ConditionalGridInputs μ ν ρ ι T π u v h χ) :
    ∀ᵐ w ∂ν, OrbitProjectionBounds (ρ w) (π w) (u w) (v w) h χ := by
  let _ : IsProbabilityMeasure μ := hc.1
  exact hc.ae_orbitProjectionBounds hχ htrack
    (hgrids.ae_orbitGridData hc.2.1 hc.2.2.1)

end CriticalAMO
