module

public import AA_LocalMass
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped NNReal ENNReal Topology

variable {X : Type*} [EMetricSpace X] [MeasurableSpace X]
  {ν : Measure X} {h χ : ℝ} {K : Set X}

/-- The mass estimate at discrete exponential scales, allowing a starting
time depending on the center of the ball. -/
def ExponentialBallBound (ν : Measure X) (x : X) (a b : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ν (closedEBall x (ENNReal.ofReal (Real.exp (-b * n)))) ≤
    ENNReal.ofReal (Real.exp (-a * n))

/-- Countably many rates approximate the entropy and expansion. For each
rate the restricted projections need only detect positive mass, and
need not share a common starting time for the small-ball bounds. -/
def ExponentialProjectionBounds (ν : Measure X) (h χ : ℝ) : Prop :=
  ∃ a b : ℕ → ℝ, Tendsto a atTop (𝓝 h) ∧ Tendsto b atTop (𝓝 χ) ∧
    ∀ j, 0 < b j ∧ ∃ μ : ℕ → Measure X,
      (∀ E : Set X, (∀ m, μ m E = 0) → ν E = 0) ∧
      ∀ m, ∀ᵐ x ∂μ m, ExponentialBallBound (μ m) x (a j) (b j)

/-- Bracket a positive radius by consecutive admissible scales. -/
private theorem bracket_radius {R : ℕ → ℝ≥0∞} (hR : Tendsto R atTop (𝓝 0))
    {N : ℕ} {r : ℝ≥0∞} (hr : 0 < r) (hrN : r ≤ R N) :
    ∃ n, N ≤ n ∧ R (n + 1) < r ∧ r ≤ R n := by
  classical
  have he : ∃ k, N ≤ k ∧ R k < r :=
    ((eventually_ge_atTop N).and (hR.eventually (gt_mem_nhds hr))).exists
  obtain ⟨hN, hk⟩ := Nat.find_spec he
  have hlt : N < Nat.find he := lt_of_le_of_ne hN (fun e => hk.not_ge (e ▸ hrN))
  refine ⟨Nat.find he - 1, by omega, by rwa [Nat.sub_add_cancel (by omega)], ?_⟩
  exact le_of_not_gt fun h =>
    Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega) ⟨by omega, h⟩

/-- Interpolate (H5) on all sufficiently small radii. Passing to a
strictly smaller exponent absorbs the loss of one exponential step. -/
theorem lowerMassExponent_of_exponentialBallBound {x : X}
    (hχ : 0 < χ) (hb : ExponentialBallBound ν x h χ) :
    LowerMassExponent ν x (h / χ) := by
  intro d _ hd
  let R : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp (-χ * n))
  have hR : Tendsto R atTop (𝓝 0) := by
    simpa [R, Function.comp_def, neg_mul] using ENNReal.tendsto_ofReal
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop hχ tendsto_natCast_atTop_atTop))
  have hgap : 0 < h - (d : ℝ) * χ := sub_pos.mpr ((lt_div_iff₀ hχ).mp hd)
  have hadm : ∀ᶠ n : ℕ in atTop, (d : ℝ) * χ ≤ (h - (d : ℝ) * χ) * n :=
    (Tendsto.const_mul_atTop hgap tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.and hadm)
  refine ⟨R N, ENNReal.ofReal_pos.mpr (Real.exp_pos _), ?_⟩
  intro r hr hrN
  obtain ⟨n, hn, hlo, hhi⟩ := bracket_radius hR hr hrN
  obtain ⟨hmass, hn'⟩ := hN n hn
  refine (measure_mono (closedEBall_subset_closedEBall hhi)).trans (hmass.trans ?_)
  refine le_trans ?_ (ENNReal.rpow_le_rpow hlo.le d.coe_nonneg)
  dsimp only [R]
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, Nat.cast_add, Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))

/-- To bound dimension it suffices to choose, at each precision, one
restricted measure giving the set positive mass. No differentiation
theorem for the full projection is needed. -/
theorem ofReal_le_dimH_of_exponentialProjectionBounds [BorelSpace X]
    (hχ : 0 < χ) (hproj : ExponentialProjectionBounds ν h χ) (hm : 0 < ν K) :
    ENNReal.ofReal (h / χ) ≤ dimH K := by
  obtain ⟨a, b, ha, hb, hμ⟩ := hproj
  refine le_of_tendsto' (ENNReal.tendsto_ofReal (ha.div hb hχ.ne')) ?_
  intro j
  obtain ⟨hbj, μ, hcover, hmass⟩ := hμ j
  have hex : ∃ m, 0 < μ m K := by
    by_contra! hn
    exact hm.ne' (hcover K fun m => le_antisymm (hn m) zero_le)
  obtain ⟨m, hm'⟩ := hex
  refine ofReal_le_dimH_of_lowerMassExponent hm' ?_
  filter_upwards [hmass m] with x hx _
  exact lowerMassExponent_of_exponentialBallBound hbj hx

/-- A finite Hamming ball has the entropy bound from (H5), without an
asymptotic correction. Assign weight `1-p` for agreement and `p/J` for
each different symbol; the total weight is at most one. -/
theorem card_le_exp_of_hammingDist_le
    {J n : ℕ} (hJ : 0 < J) {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (x : Fin n → Fin J) (A : Finset (Fin n → Fin J))
    (hA : ∀ y ∈ A, (hammingDist x y : ℝ) ≤ p * n) :
    (A.card : ℝ) ≤ Real.exp ((Real.binEntropy p + p * Real.log J) * n) := by
  have hJr : 0 < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hu : 0 < 1 - p := by linarith
  have hv : 0 < p / (J : ℝ) := div_pos hp hJr
  let Δ := Real.log (p / (J : ℝ)) - Real.log (1 - p)
  have hΔ : Δ ≤ 0 := by
    apply sub_nonpos.mpr
    apply Real.log_le_log hv
    have h1 : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
    exact (div_le_self hp.le h1).trans (by linarith)
  let w : Fin n → Fin J → ℝ := fun i c =>
    Real.exp (Real.log (1 - p) + if x i ≠ c then Δ else 0)
  have hw (i : Fin n) (c : Fin J) : 0 ≤ w i c := (Real.exp_pos _).le
  have hsum (i : Fin n) : ∑ c, w i c ≤ 1 := by
    calc
      _ ≤ ∑ c : Fin J, ((if x i = c then 1 - p else 0) + p / (J : ℝ)) := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases he : x i = c
        · simpa [w, he, Real.exp_log hu] using hv.le
        · simp [w, he, Δ, Real.exp_log hv]
      _ = 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hJr.ne']
        simp
  have htotal : (∑ y : Fin n → Fin J, ∏ i, w i (y i)) ≤ 1 := by
    rw [← Fintype.prod_sum w]
    exact Finset.prod_le_one₀ (fun i _ => Finset.sum_nonneg (fun c _ => hw i c))
      (fun i _ => hsum i)
  let H := Real.binEntropy p + p * Real.log J
  have hpoint (y : Fin n → Fin J) (hy : y ∈ A) :
      Real.exp (-(H * n)) ≤ ∏ i, w i (y i) := by
    dsimp only [w]
    rw [← Real.exp_sum, Real.exp_le_exp, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      nsmul_eq_mul]
    change -(H * n) ≤ (n : ℝ) * Real.log (1 - p) + (hammingDist x y : ℝ) * Δ
    refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonpos_right (hA y hy) hΔ) _)
    simp only [H, Δ, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def,
      Real.log_div hp.ne' hJr.ne']
    exact le_of_eq (by ring)
  have hbound : (∑ _y ∈ A, Real.exp (-(H * n))) ≤ 1 := by
    refine (Finset.sum_le_sum hpoint).trans (le_trans ?_ htotal)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun y _ _ => Finset.prod_nonneg fun i _ => hw i (y i))
  rw [Finset.sum_const, nsmul_eq_mul, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _), one_mul] at hbound
  exact hbound

private theorem measurableSet_exponentialBallBound [BorelSpace X] [SecondCountableTopology X]
    [SFinite ν] (a b : ℝ) : MeasurableSet {x | ExponentialBallBound ν x a b} := by
  have hball (r : ℝ≥0∞) : Measurable (fun x => ν (closedEBall x r)) := by
    exact measurable_measure_prodMk_left (ν := ν) (s := {u : X × X | edist u.2 u.1 ≤ r})
      (measurableSet_le (measurable_snd.edist measurable_fst) measurable_const)
  simp only [ExponentialBallBound, eventually_atTop, ofPred_exists, ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ => MeasurableSet.iInter
    fun _ => measurableSet_le (hball _) measurable_const

/-- From typical code masses and proximity of codes to (H5). The measure
can be the unnormalized restriction to a good set. Codes live on the
source; their projected images are not assumed to be disjoint. -/
theorem ae_exponentialBallBound_of_hamming
    [BorelSpace X] [SecondCountableTopology X]
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {π : Y → X} (hπ : Measurable π) {J m : ℕ} (hJ : 0 < J)
    {p a b : ℝ} (hp : 0 < p) (hp' : p ≤ 1 / 2) (code : ∀ n : ℕ, Y → Fin n → Fin J)
    (hcode : ∀ᶠ n : ℕ in atTop, ∀ u, μ {z | code n z = u} ≤ ENNReal.ofReal (Real.exp (-a * n)))
    (hclose : ∀ᵐ z ∂μ, ∀ᶠ n : ℕ in atTop, ∀ᵐ z' ∂μ,
      edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
        (hammingDist (code n z) (code n z') : ℝ) ≤ m + p / 2 * n) :
    ∀ᵐ x ∂μ.map π, ExponentialBallBound (μ.map π) x
      (a - (Real.binEntropy p + p * Real.log J)) b := by
  apply (ae_map_iff hπ.aemeasurable (measurableSet_exponentialBallBound _ _)).2
  have hlarge : ∀ᶠ n : ℕ in atTop, (m : ℝ) ≤ p / 2 * n :=
    (Tendsto.const_mul_atTop (half_pos hp) tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  filter_upwards [hclose] with z hz
  unfold ExponentialBallBound
  filter_upwards [hcode, hz, hlarge] with n hcode' hclose' hm
  let A := Finset.univ.filter fun u : Fin n → Fin J =>
    (hammingDist (code n z) u : ℝ) ≤ p * n
  let C := fun u : Fin n → Fin J => {z' | code n z' = u}
  have hcard := card_le_exp_of_hammingDist_le hJ hp hp' (code n z) A
    (fun _ hu => (Finset.mem_filter.mp hu).2)
  rw [Measure.map_apply hπ isClosed_closedEBall.measurableSet]
  have hcover : π ⁻¹' closedEBall (π z) (ENNReal.ofReal (Real.exp (-b * n))) ≤ᵐ[μ]
      ⋃ u ∈ A, C u := by
    filter_upwards [hclose'] with z' hz' hzclose
    have hd := hz' (mem_closedEBall.mp hzclose)
    exact mem_iUnion₂.mpr ⟨code n z', Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by linarith⟩, rfl⟩
  refine (measure_mono_ae hcover).trans ((measure_biUnion_finset_le A C).trans ?_)
  refine (Finset.sum_le_sum (s := A) (fun u _ => hcode' u)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {π : Y → X}

/-- Conditional typical-code estimates for a fixed grid and fixed
precision. The projection is not required to be continuous or injective. -/
def TypicalProjectionCodes (μ : Measure Y) (π : Y → X) (J : ℕ) (a b τ : ℝ) : Prop :=
  ∃ (code : ∀ n : ℕ, Y → Fin n → Fin J) (G : ℕ → Set Y),
    (∀ m, MeasurableSet (G m)) ∧ (∀ᵐ z ∂μ, z ∈ ⋃ m, G m) ∧
    ∀ m n : ℕ, m ≤ n → ∀ z ∈ G m,
      μ {z' | code n z' = code n z} ≤ ENNReal.ofReal (Real.exp (-a * n)) ∧
      ∀ z' ∈ G m, edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
        (hammingDist (code n z) (code n z') : ℝ) ≤ m + τ * n

/-- Entropy of a countable sequence of finite partitions tends to the
target entropy. Only the good-set and coding inputs of §2.2 are assumed. -/
def HammingProjectionBounds (μ : Measure Y) (π : Y → X) (h χ : ℝ) : Prop :=
  ∃ (J : ℕ → ℕ) (H : ℕ → ℝ), (∀ j, 0 < J j) ∧ Tendsto H atTop (𝓝 h) ∧
    ∀ j ε τ, 0 < ε → 0 < τ → τ < 1 / 4 →
      TypicalProjectionCodes μ π (J j) (H j - ε) (χ + ε) τ

/-- A diagonal choice of error fractions. The alphabet size may grow
arbitrarily fast along the sequence of grids. -/
private theorem exists_small_hamming_losses (J : ℕ → ℕ)
    {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hεlim : Tendsto ε atTop (𝓝 0)) :
    ∃ p : ℕ → ℝ, (∀ j, 0 < p j) ∧ (∀ j, p j < 1 / 2) ∧
      Tendsto (fun j => Real.binEntropy (p j) + p j * Real.log (J j)) atTop (𝓝 0) := by
  have hex (j : ℕ) : ∃ p : ℝ, 0 < p ∧ p < 1 / 2 ∧
      |Real.binEntropy p + p * Real.log (J j)| < ε j := by
    have ht : Tendsto (fun n => |Real.binEntropy (ε n) + ε n * Real.log (J j)|)
        atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (((Real.binEntropy_continuous.tendsto 0).comp hεlim).add
          (hεlim.mul_const (Real.log (J j)))).abs
    obtain ⟨n, hn, hn'⟩ := ((hεlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
      (ht.eventually (gt_mem_nhds (hε j)))).exists
    exact ⟨ε n, hε n, hn, hn'⟩
  choose p hp hp' hloss using hex
  refine ⟨p, hp, hp', (tendsto_zero_iff_abs_tendsto_zero _).2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hεlim
    (fun _ => abs_nonneg _) (fun j => (hloss j).le)

omit [EMetricSpace X] in
/-- Restricted projections cover all positive-mass sets, even when the
set under test need not be measurable. -/
private theorem zero_of_restricted_projections (hπ : Measurable π)
    {G : ℕ → Set Y} (hG : ∀ᵐ z ∂μ, z ∈ ⋃ m, G m)
    (E : Set X) (hE : ∀ m, ((μ.restrict (G m)).map π) E = 0) :
    (μ.map π) E = 0 := by
  have hs : μ ≤ Measure.sum fun m => μ.restrict (G m) :=
    (Measure.restrict_eq_self_of_ae_mem hG).symm.le.trans Measure.restrict_iUnion_le
  have hmap := Measure.map_mono_of_aemeasurable hs hπ.aemeasurable
  rw [Measure.map_sum hπ.aemeasurable] at hmap
  refine le_antisymm ((hmap E).trans ?_) zero_le
  simp [Measure.sum_apply_of_countable, hE]

/-- Pass from a countable family of conditional typical-code estimates
to the restricted small-ball bounds, including the limit of the entropy
loss as the partitions are refined. -/
theorem exponentialProjectionBounds_of_hamming
    [BorelSpace X] [SecondCountableTopology X] [IsFiniteMeasure μ]
    (hπ : Measurable π) (hχ : 0 < χ) (hc : HammingProjectionBounds μ π h χ) :
    ExponentialProjectionBounds (μ.map π) h χ := by
  obtain ⟨J, H, hJ, hH, hgood⟩ := hc
  obtain ⟨ε, -, hε, hεlim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨p, hp, hp', hloss⟩ := exists_small_hamming_losses J hε hεlim
  refine ⟨fun j => H j - ε j - (Real.binEntropy (p j) + p j * Real.log (J j)),
    fun j => χ + ε j, ?_, ?_, ?_⟩
  · simpa using (hH.sub hεlim).sub hloss
  · simpa using (tendsto_const_nhds (x := χ)).add hεlim
  intro j
  obtain ⟨code, G, hG, hfull, htyp⟩ :=
    hgood j (ε j) (p j / 2) (hε j) (half_pos (hp j)) (by linarith [hp' j])
  refine ⟨add_pos hχ (hε j), fun m => (μ.restrict (G m)).map π,
    zero_of_restricted_projections hπ hfull, ?_⟩
  intro m
  refine ae_exponentialBallBound_of_hamming (m := m) hπ (hJ j) (hp j) (hp' j).le code ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    intro u
    by_cases he : ∃ z ∈ G m, code n z = u
    · obtain ⟨z, hz, rfl⟩ := he
      exact (Measure.restrict_apply_le _ _).trans (htyp m n hn z hz).1
    · rw [Measure.restrict_apply' (hG m)]
      have hempty : {z | code n z = u} ∩ G m = ∅ :=
        eq_empty_of_forall_notMem fun z hz => he ⟨z, hz.2, hz.1⟩
      rw [hempty, measure_empty]
      exact zero_le
  · filter_upwards [ae_restrict_mem (hG m)] with z hz
    filter_upwards [eventually_ge_atTop m] with n hn
    filter_upwards [ae_restrict_mem (hG m)] with z' hz'
    exact (htyp m n hn z hz).2 z' hz'

end CriticalAMO
