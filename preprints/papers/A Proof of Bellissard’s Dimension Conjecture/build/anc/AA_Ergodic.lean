module

public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Order.CountableSeparating
public import Mathlib.Topology.MetricSpace.ProperSpace.Real
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section

open Set Filter Function MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace CriticalAMO

/-!
## The full inverse branches of the continued-fraction map

The argument uses only Lebesgue measure. In particular, it does not require
a prior ergodicity theorem or a change of measure to the Gauss probability.
-/

namespace GaussBranches

private abbrev U := Ioo (0 : ℝ) 1

/-- A bound for the outer measure of an arbitrary set from a one-sided
distance estimate. In particular, no measurability of the image is needed. -/
theorem volume_le_mul_image {s : Set ℝ} {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (g x) (g y)) :
    volume s ≤ ENNReal.ofReal K * volume (g '' s) := by
  have hi : InjOn g s := by
    intro x hx y hy hxy
    apply dist_le_zero.mp
    simpa only [hxy, dist_self, mul_zero] using h x hx y hy
  let L : ℝ≥0 := ⟨K, hK⟩
  have hl : LipschitzOnWith L (invFunOn g s) (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy]
    exact h x hx y hy
  have hvol := hl.hausdorffMeasure_image_le (show (0 : ℝ) ≤ 1 by norm_num)
  rw [hausdorffMeasure_real, hi.invFunOn_image (Subset.refl s),
      ENNReal.rpow_one] at hvol
  change volume s ≤ ENNReal.ofReal (L : ℝ) * volume (g '' s)
  rw [ENNReal.ofReal_coe_nnreal]
  exact hvol

/-- The denominator alone controls the distance under a continued-fraction
prefix. This avoids carrying the two numerator coefficients. -/
private def DistFormula (g : ℝ → ℝ) (q p : ℝ) : Prop :=
  ∀ y ∈ U, ∀ z ∈ U, dist (g y) (g z) * ((q + p * y) * (q + p * z)) = dist y z

private theorem dist_upper {g : ℝ → ℝ} {q p : ℝ}
    (hq : 1 ≤ q) (hp : 0 ≤ p) (h : DistFormula g q p) {y z : ℝ}
    (hy : y ∈ U) (hz : z ∈ U) :
    dist (g y) (g z) ≤ 1 / q ^ 2 := by
  have hq0 : 0 < q := by linarith
  apply (le_div_iff₀ (by positivity : 0 < q ^ 2)).2
  calc
    _ ≤ dist (g y) (g z) * ((q + p * y) * (q + p * z)) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (le_add_of_nonneg_right (mul_nonneg hp hy.1.le))
          (le_add_of_nonneg_right (mul_nonneg hp hz.1.le)) hq0.le
          (by linarith [mul_nonneg hp hy.1.le])) dist_nonneg
    _ = dist y z := h y hy z hz
    _ ≤ 1 := by
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hy.1, hy.2, hz.1, hz.2]

private theorem dist_lower {g : ℝ → ℝ} {q p : ℝ}
    (hq : 1 ≤ q) (hp : 0 ≤ p) (hpq : p ≤ q) (h : DistFormula g q p)
    {y z : ℝ} (hy : y ∈ U) (hz : z ∈ U) :
    dist y z ≤ 4 * q ^ 2 * dist (g y) (g z) := by
  have key : ∀ t ∈ U, q + p * t ≤ 2 * q := by
    intro t ht
    linarith [mul_le_mul_of_nonneg_left ht.2.le hp]
  rw [← h y hy z hz, mul_comm (4 * q ^ 2)]
  apply mul_le_mul_of_nonneg_left _ dist_nonneg
  rw [show 4 * q ^ 2 = 2 * q * (2 * q) by ring]
  exact mul_le_mul (key _ hy) (key _ hz)
    (by linarith [mul_nonneg hp hz.1.le]) (by linarith)

private noncomputable def branch (a : ℕ) (x : ℝ) : ℝ := 1 / ((a : ℝ) + x)

private theorem one_le_digit {a : ℕ} (ha : 0 < a) : 1 ≤ (a : ℝ) := by
  exact_mod_cast ha

private theorem branch_maps {a : ℕ} (ha : 0 < a) : MapsTo (branch a) U U := by
  intro x hx
  have hden : 1 < (a : ℝ) + x := by linarith [hx.1, one_le_digit ha]
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_iff₀ (by linarith : 0 < (a : ℝ) + x)).2
    (by linarith)⟩

private theorem branch_dist {a : ℕ} (_ha : 0 < a) :
    DistFormula (branch a) a 1 := by
  intro y hy z hz
  have hy' : 0 < (a : ℝ) + y := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hy.1
  have hz' : 0 < (a : ℝ) + z := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hz.1
  have heq : (branch a y - branch a z) * ((a + y) * (a + z)) = z - y := by
    unfold branch
    field_simp
    ring
  rw [Real.dist_eq, Real.dist_eq, one_mul, one_mul,
    ← abs_of_pos (mul_pos hy' hz'), ← abs_mul, heq, abs_sub_comm]

/-- Every single inverse branch on the open unit interval is nonsingular. -/
theorem branch_ae {a : ℕ} (ha : 0 < a) {P : ℝ → Prop}
    (h : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), P y) :
    ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), P (1 / ((a : ℝ) + y)) := by
  change ∀ᵐ y ∂volume.restrict U, P (branch a y)
  rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at h ⊢
  let s := {y | ¬ (y ∈ U → P (branch a y))}
  have hs : s ⊆ U := fun y hy ↦ by_contra fun hn ↦ hy fun h' ↦ (hn h').elim
  have hsub : branch a '' s ⊆ {y | ¬ (y ∈ U → P y)} := by
    rintro _ ⟨y, hy, rfl⟩ H
    exact hy fun hy' ↦ H (branch_maps ha hy')
  have hzero := measure_mono_null hsub h
  have hle := volume_le_mul_image (g := branch a) (s := s)
    (K := 4 * (a : ℝ) ^ 2) (by positivity)
    (fun _ hy _ hz ↦ dist_lower (one_le_digit ha) zero_le_one (one_le_digit ha)
      (branch_dist ha) (hs hy) (hs hz))
  rw [hzero, mul_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private theorem compose_dist {g : ℝ → ℝ} {q p : ℝ} {a : ℕ}
    (h : DistFormula g q p) (ha : 0 < a) :
    DistFormula (g ∘ branch a) (q * a + p) q := by
  intro y hy z hz
  have heq : ∀ t ∈ U, q * a + p + q * t = (q + p * branch a t) * (a + t) := by
    intro t ht
    have : 0 < (a : ℝ) + t := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) ht.1
    unfold branch
    field_simp
    ring
  rw [comp_apply, comp_apply, heq y hy, heq z hz, mul_mul_mul_comm,
      ← mul_assoc, h _ (branch_maps ha hy) _ (branch_maps ha hz)]
  simpa only [one_mul] using branch_dist ha y hy z hz

private theorem tail_exists {x : ℝ} (hx : x ∈ U) (hx' : Irrational x) :
    ∃ (a : ℕ) (z : ℝ), 0 < a ∧ z ∈ U ∧ Irrational z ∧ branch a z = x := by
  let a := ⌊x⁻¹⌋₊
  have hi : 1 < x⁻¹ := one_lt_inv₀ hx.1 |>.2 hx.2
  have ha : 1 ≤ a := (Nat.one_le_floor_iff _).2 hi.le
  have hz := hx'.inv.sub_natCast a
  have hle : (a : ℝ) ≤ x⁻¹ := Nat.floor_le (by linarith)
  have hlt : x⁻¹ < (a : ℝ) + 1 := Nat.lt_floor_add_one _
  refine ⟨a, x⁻¹ - a, ha, ⟨lt_of_le_of_ne (sub_nonneg.2 hle) hz.ne_zero.symm,
      by linarith⟩, hz, ?_⟩
  simp only [branch, add_sub_cancel, one_div, inv_inv]

private theorem prefix_exists {s : Set ℝ} {x : ℝ} (hx : x ∈ U) (hx' : Irrational x)
    (hs : ∀ a : ℕ, 0 < a → ∀ᵐ y ∂volume.restrict U, y ∈ s → branch a y ∈ s)
    (n : ℕ) :
    ∃ (g : ℝ → ℝ) (q p z : ℝ),
      1 ≤ q ∧ 0 ≤ p ∧ p ≤ q ∧ n ≤ q + p ∧
      z ∈ U ∧ Irrational z ∧ g z = x ∧ DistFormula g q p ∧
      (∀ᵐ y ∂volume.restrict U, y ∈ s → g y ∈ s) := by
  induction n with
  | zero =>
    refine ⟨id, 1, 0, x, le_rfl, le_rfl, zero_le_one, by norm_num,
        hx, hx', rfl, ?_, Eventually.of_forall fun _ h ↦ h⟩
    simp [DistFormula]
  | succ n ih =>
    obtain ⟨g, q, p, z, hq, hp, hpq, hn, hz, hz', hg, hd, h⟩ := ih
    obtain ⟨a, t, ha, ht, ht', heq⟩ := tail_exists hz hz'
    have hle : q ≤ q * a + p := by
      nlinarith [one_le_digit ha]
    refine ⟨g ∘ branch a, q * a + p, q, t, hq.trans hle, by linarith, hle,
        ?_, ht, ht', ?_, compose_dist hd ha, ?_⟩
    · push_cast
      nlinarith [one_le_digit ha]
    · rw [comp_apply, heq, hg]
    · filter_upwards [hs a ha, branch_ae ha h] with y hy hy' using fun hys ↦ hy' (hy hys)

/-- The part of an invariant set in a ball covering a prefix image
controls the measure of the entire set in the unit interval. -/
private theorem volume_prefix {s : Set ℝ} {g : ℝ → ℝ} {q p z : ℝ}
    (hq : 1 ≤ q) (hp : 0 ≤ p) (hpq : p ≤ q) (hz : z ∈ U)
    (hd : DistFormula g q p)
    (h : ∀ᵐ y ∂volume.restrict U, y ∈ s → g y ∈ s) :
    volume (s ∩ U) ≤ ENNReal.ofReal (4 * q ^ 2) *
        volume (s ∩ closedBall (g z) (1 / q ^ 2)) := by
  let t := (s ∩ U) ∩ (g ⁻¹' s)
  have hlo : volume (s ∩ U) ≤ volume t := by
    apply measure_mono_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with y hy
    exact fun hys ↦ ⟨hys, hy hys.2 hys.1⟩
  have hsub : g '' t ⊆ s ∩ closedBall (g z) (1 / q ^ 2) := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hy.2, mem_closedBall.mpr (dist_upper hq hp hd hy.1.2 hz)⟩
  refine hlo.trans ((volume_le_mul_image (g := g) (K := 4 * q ^ 2)
    (by positivity) ?_).trans (mul_le_mul_right (measure_mono hsub) _))
  exact fun _ hy _ ht ↦ dist_lower hq hp hpq hd hy.1.2 ht.1.2

private theorem scale_ratio (x : ℝ) {q : ℝ} (hq : 1 ≤ q) (m : ℝ≥0∞) :
    ENNReal.ofReal (4 * q ^ 2) * m =
    8 * (m / volume (closedBall x (1 / q ^ 2))) := by
  have hq' : 0 < q := by linarith
  rw [Real.volume_closedBall]
  have heq : ENNReal.ofReal (4 * q ^ 2) * ENNReal.ofReal (2 * (1 / q ^ 2)) = 8 := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    have hreal : 4 * q ^ 2 * (2 * (1 / q ^ 2)) = 8 := by field_simp; ring
    rw [hreal]
    norm_num
  rw [← heq, mul_assoc, ENNReal.mul_div_cancel (by positivity) ENNReal.ofReal_ne_top]

/-- A forward-invariant set has lower relative measure at least one
eighth its global mass along arbitrarily small balls at each irrational
point of the open unit interval. -/
theorem exists_radius {s : Set ℝ} {x δ : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx' : Irrational x) (hδ : 0 < δ)
    (hs : ∀ a : ℕ, 0 < a → ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      y ∈ s → 1 / ((a : ℝ) + y) ∈ s) :
    ∃ r ∈ Ioo (0 : ℝ) δ, volume (s ∩ Ioo (0 : ℝ) 1) ≤
      8 * (volume (s ∩ closedBall x r) / volume (closedBall x r)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  obtain ⟨g, q, p, z, hq, hp, hpq, hsum, hz, _, heq, hd, h⟩ := prefix_exists hx hx' hs n
  have hq' : 0 < q := by linarith
  have hsmall : 1 / q ^ 2 < δ := by
    have hlt : 1 / δ < q ^ 2 := by
      rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring] at hn
      nlinarith
    apply (div_lt_iff₀ (by positivity : 0 < q ^ 2)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hδ).mp hlt
  refine ⟨1 / q ^ 2, ⟨by positivity, hsmall⟩, ?_⟩
  rw [← heq, ← scale_ratio _ hq]
  exact volume_prefix hq hp hpq hz hd h

private theorem ae_irrational : ∀ᵐ x : ℝ ∂volume, Irrational x := by
  rw [ae_iff]
  simp only [Irrational, not_not, Set.ofPred_mem_eq]
  exact (Set.countable_range ((↑) : ℚ → ℝ)).measure_zero (volume : Measure ℝ)

/-- A measurable set which is carried into itself almost everywhere by
each inverse branch is null or conull in the open unit interval. -/
theorem zero_one {s : Set ℝ} (hm : MeasurableSet s)
    (hs : ∀ a : ℕ, 0 < a → ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1),
      y ∈ s → 1 / ((a : ℝ) + y) ∈ s) :
    (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∈ s) ∨
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ s) := by
  by_cases h0 : volume (s ∩ U) = 0
  · right
    rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]
    simpa using h0
  left
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_irrational,
    Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hm] with x hx' hd hx
  by_contra hn
  rw [Set.indicator_of_notMem hn] at hd
  have ht := ENNReal.Tendsto.const_mul (a := 8) hd (Or.inr (by norm_num))
  rw [mul_zero] at ht
  have hev := ht.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h0))
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
  obtain ⟨r, hr, hmass⟩ := exists_radius hx hx' hδ hs
  exact (not_lt_of_ge hmass) (hδ' hr)

end GaussBranches

/-- A measurable observable that does not decrease along any inverse
branch of the regular continued-fraction map is a.e. constant. -/
theorem ae_const_of_le_gauss_branches {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ a : ℕ, 0 < a → ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      f x ≤ f (1 / ((a : ℝ) + x))) :
    ∃ c, f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] const ℝ c := by
  refine @exists_eventuallyEq_const_of_forall_separating ℝ ℝ≥0∞ _ _ f _
    _ (HasCountableSeparatingOn.range_Ioi (X := ℝ≥0∞)) ?_
  rintro _ ⟨c, rfl⟩
  apply GaussBranches.zero_one (hf (measurableSet_Ioi (a := c)))
  intro a ha
  filter_upwards [hinv a ha] with x h using fun h' ↦ lt_of_lt_of_le h' h

/-- In particular, a.e. equality on each inverse branch implies a.e. constancy. -/
theorem ae_const_of_gauss_branches {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ a : ℕ, 0 < a → ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      f (1 / ((a : ℝ) + x)) = f x) :
    ∃ c, f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] const ℝ c := by
  apply ae_const_of_le_gauss_branches hf
  intro a ha
  filter_upwards [hinv a ha] with x h using h.ge

/-- Reflection symmetry reduces the whole family of branch inequalities
to just the first one. Indeed the next inverse branch is the reflection
of the first branch applied to the preceding one. -/
theorem ae_const_of_reflection_le_first_branch {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    (href : ∀ x : ℝ, f (1 - x) = f x)
    (hle : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), f x ≤ f (1 / (1 + x))) :
    ∃ c, f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] const ℝ c := by
  apply ae_const_of_le_gauss_branches hf
  intro a ha
  change 1 ≤ a at ha
  induction a, ha using Nat.le_induction with
  | base => simpa using hle
  | succ a ha ih =>
    filter_upwards [ih, GaussBranches.branch_ae ha hle, ae_restrict_mem measurableSet_Ioo]
      with x hx hnext hxU
    have hpos : 0 < (a : ℝ) + x := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) hxU.1
    have hstep : 1 / ((↑(a + 1) : ℝ) + x) = 1 - 1 / (1 + 1 / ((a : ℝ) + x)) := by
      push_cast
      rw [add_right_comm (a : ℝ) 1 x]
      field_simp
      ring
    rw [hstep, href]
    exact hx.trans hnext

end CriticalAMO
