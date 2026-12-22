module

public import AA_EmpiricalCells
public import AA_CodeTailRates

/-! # Empirical entropy budgets for the transverse word estimates

The empirical averages have one weak limit. At each fixed mesh and
cutoff, only the one-symbol cells and finite base codes need null
boundaries. The length and conditioning code used to approximate the
entropy rate may depend on this choice.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter
open scoped Topology

variable {X Ω I W : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Ω] {base : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {σ : Measure X} {μ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure μ]
  {E : LowerEnvelope Ω I} {p : ℕ → X → Ω} {n : ℕ → ℕ}
  {T : Ω → Ω} {J : ℕ} {Q : Ω → Fin J}
  {Z : ℕ → X → W} {Y : ℕ → X → Fin J} {S : Set X} {d : ℕ → X → X → ℝ}
  {s κ δ A R τ : ℝ} {a K : ℕ → ℕ} {cut : ℕ}

/-- The entropy budget at fixed grid and cutoff, with both error
terms explicit. Its proof passes all finite conditional block estimates
to the entropy rate, not just one particular table. -/
theorem WordGeometry.relativeGridEntropy_bound (h : WordGeometry E S Z p d δ A R) (M : ℕ)
    (hp : ∀ i, AEMeasurable (p i) σ)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hs : 0 ≤ s)
    (hY : ∀ i v, MeasurableSet {x | Y i x = v})
    (r : ResidualCode σ Y Z (tailCard a K cut)) (hK : ∀ i, 0 < K i)
    (hn : Tendsto n atTop atTop) (hμ : EmpiricalLimit σ p n μ)
    (hτ : Tendsto (fun N => tailCost a K cut N / N) atTop (𝓝 τ))
    (hT : MeasurePreserving T μ μ) (hcont : ∀ᵐ z ∂μ, ContinuousAt T z)
    (hb : base ≤ mΩ) (hinv : base.comap T = base)
    (hQ : ∀ v, MeasurableSet {z | Q z = v}) (hQbd : ∀ v, μ (frontier {z | Q z = v}) = 0)
    (hcode : ∀ i, ∀ᵐ x ∂σ, ∀ l : ℕ, Y (i + l) x = Q (T^[l] (p i x)))
    {D : ℕ → Type*} [∀ j, Fintype (D j)] (C : ∀ j, Ω → D j) (b : ∀ j, ℕ → D j)
    (hmono : Monotone (fun j => finiteCodeSpace (C j)))
    (hexh : (⨆ j, finiteCodeSpace (C j)) = base)
    (hCbd : ∀ j u, μ (frontier {z | C j z = u}) = 0)
    (hbase : ∀ j i, ∀ᵐ x ∂σ, C j (p i x) = b j i) :
    s * ((∫ z, E.L M z ∂μ) - (E.B + M * δ)) - τ ≤ relativeGridEntropy μ base T Q := by
  refine le_relativeGridEntropy_of_condCodeEntropy_bounds hT hb hinv hQ C hmono hexh ?_
  intro k _ j
  have hle : finiteCodeSpace (C j) ≤ mΩ :=
    (le_iSup (fun i => finiteCodeSpace (C i)) j).trans (hexh.le.trans hb)
  have hC (u) : MeasurableSet {z | C j z = u} := hle _ (finiteCodeSpace_cell (C j) u)
  exact h.entropy_bound M hp hS hf hs hY (b j) r hK hn hμ (hτ.comp hn)
    (hμ.tendsto_empiricalBlockLaw hp hT.measurable hQ hC hY (hbase j) hcode k
      (fun u v => frontier_inter_null (hCbd j u) (frontier_forwardWord_null hT hcont hQbd k v)))

/-- The mesh-dependent alphabet factor is chosen *after* the orbit.
A countable intersection allows all integral factors simultaneously. -/
def TypicalDigitTails (a : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, 0 < L → ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ cut,
    Tendsto (fun N => tailCost a (fun i => L * (1 + a i)) cut N / N) atTop (𝓝 (t cut))

theorem ae_typicalDigitTails {B : Type*} [MeasurableSpace B] {ν : Measure B}
    [IsProbabilityMeasure ν] {F : B → B} {digit : B → ℕ}
    (hF : Ergodic F ν) (hd : Measurable digit)
    (hi : Integrable (fun x => Real.log (1 + (digit x : ℝ))) ν) :
    ∀ᵐ x ∂ν, TypicalDigitTails (fun i => digit (F^[i] x)) := by
  unfold TypicalDigitTails
  refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun hL => ?_
  obtain ⟨t, ht, h⟩ := ae_tendsto_digit_tailCost_div hF hd hL hi
  exact h.mono fun _ hx => ⟨t, ht, hx⟩

omit [PseudoMetricSpace X] [PseudoMetricSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] [IsProbabilityMeasure σ] in
theorem ae_iterate_observations (h : ∀ i, ∀ᵐ x ∂σ, p (i+1) x = T (p i x)) :
    ∀ᵐ x ∂σ, ∀ i l : ℕ, p (i+l) x = T^[l] (p i x) := by
  filter_upwards [ae_all_iff.mpr h] with x hx i l
  induction l with
  | zero => rfl
  | succ l ih => rw [← Nat.add_assoc, hx, ih, Function.iterate_succ_apply']

omit [PseudoMetricSpace X] [PseudoMetricSpace Ω] [OpensMeasurableSpace Ω]
  [IsProbabilityMeasure σ] in
/-- Measurable representatives of the grid observations give the same
windows almost surely. On small digits the grid itself recovers the
full symbol; on other digits only the finite support is needed. -/
theorem exists_grid_residualCode [Countable W] (hp : ∀ i, AEMeasurable (p i) σ)
    (hstep : ∀ i, ∀ᵐ x ∂σ, p (i+1) x = T (p i x))
    (hZ : ∀ i w, MeasurableSet {x | Z i x = w}) (hK : ∀ i, 0 < K i)
    (supp : ℕ → Finset W) (hcard : ∀ i, (supp i).card ≤ K i)
    (hsupp : ∀ᵐ x ∂σ, ∀ i, Z i x ∈ supp i)
    (hQ : ∀ v, MeasurableSet {z | Q z = v})
    (hsmall : ∀ᵐ x ∂σ, ∀ᵐ y ∂σ, ∀ i, a i ≤ cut → Q (p i y) = Q (p i x) → Z i y = Z i x) :
    ∃ Y : ℕ → X → Fin J, (∀ i v, MeasurableSet {x | Y i x = v}) ∧
      (∀ i, ∀ᵐ x ∂σ, ∀ l : ℕ, Y (i + l) x = Q (T^[l] (p i x))) ∧
      Nonempty (ResidualCode σ Y Z (tailCard a K cut)) := by
  let Y (i : ℕ) (x : X) := Q ((hp i).mk (p i) x)
  have he : ∀ᵐ x ∂σ, ∀ i, Y i x = Q (p i x) := ae_all_iff.mpr fun i =>
    (hp i).ae_eq_mk.mono fun _ hx => congrArg Q hx.symm
  refine ⟨Y, fun i v => (hp i).measurable_mk (hQ v), ?_,
    exists_residualCode_of_finite_support hZ hK supp hcard hsupp ?_⟩
  · intro i
    filter_upwards [he, ae_iterate_observations hstep] with x hx ht l
    rw [hx, ht]
  · filter_upwards [hsmall, he] with x hx hxe
    filter_upwards [hx, he] with y hy hye i hi h
    exact hy i hi ((hye i).symm.trans (h.trans (hxe i)))

/-- Geometric and one-symbol data before the finite empirical tests.
The set, alphabet, support constant and transverse comparison constants
may all depend on the mesh. No empirical table or conditional entropy
approximation is assumed. -/
def FineWordGrids (E : LowerEnvelope Ω I) (σ : Measure X) (p : ℕ → X → Ω)
    (μ : Measure Ω) (base : MeasurableSpace Ω) (T : Ω → Ω) (a : ℕ → ℕ) (H : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (W : Type) (_ : Countable W) (Z : ℕ → X → W) (S : Set X) (d : ℕ → X → X → ℝ)
      (δ A R : ℝ) (L : ℕ) (supp : ℕ → Finset W),
      δ ≤ ε ∧ (∀ᵐ x ∂σ, x ∈ S) ∧ WordGeometry E S Z p d δ A R ∧
      (∀ i w, MeasurableSet {x | Z i x = w}) ∧ 0 < L ∧
      (∀ i, (supp i).card ≤ L * (1 + a i)) ∧ (∀ᵐ x ∂σ, ∀ i, Z i x ∈ supp i) ∧
      ∀ᶠ cut in atTop, ∃ (J : ℕ) (Q : Ω → Fin J),
        (∀ v, MeasurableSet[mΩ] {z | Q z = v}) ∧ (∀ v, μ (frontier {z | Q z = v}) = 0) ∧
        (∀ᵐ x ∂σ, ∀ᵐ y ∂σ, ∀ i, a i ≤ cut → Q (p i y) = Q (p i x) → Z i y = Z i x) ∧
        relativeGridEntropy (mΩ := mΩ) μ base T Q ≤ H

/-- Choose a fine mesh, then remove the large digits, then choose a
long block and a fine base code. All the finite table limits hold
along the given empirical subsequence. -/
theorem EntropyApprox.of_fine_grids {H : ℝ} (hp : ∀ i, AEMeasurable (p i) σ)
    (hstep : ∀ i, ∀ᵐ x ∂σ, p (i+1) x = T (p i x))
    (hn : Tendsto n atTop atTop) (hμ : EmpiricalLimit σ p n μ)
    (hT : MeasurePreserving T μ μ) (hcont : ∀ᵐ z ∂μ, ContinuousAt T z)
    (hb : base ≤ mΩ) (hinv : base.comap T = base)
    {D : ℕ → Type} [∀ j, Fintype (D j)] (C : ∀ j, Ω → D j) (b : ∀ j, ℕ → D j)
    (hmono : Monotone (fun j => finiteCodeSpace (C j)))
    (hexh : (⨆ j, finiteCodeSpace (C j)) = base)
    (hCbd : ∀ j u, μ (frontier {z | C j z = u}) = 0)
    (hbase : ∀ j i, ∀ᵐ x ∂σ, C j (p i x) = b j i)
    (htail : TypicalDigitTails a) (hg : FineWordGrids E σ p μ base T a H) :
    EntropyApprox E μ H σ := by
  refine ⟨p, n, hp, hn, hμ, fun ε hε => ?_⟩
  obtain ⟨W, hW, Z, S, d, δ, A, R, L, supp, hδ, hS, hgeom, hZ, hL, hcard, hsupp, hgr⟩ :=
    hg ε hε
  obtain ⟨t, ht, hcost⟩ := htail L hL
  obtain ⟨cut, ⟨J, Q, hQ, hQbd, hsmall, hrate⟩, htcut⟩ :=
    (hgr.and (ht.eventually (gt_mem_nhds hε))).exists
  let K (i : ℕ) := L * (1 + a i)
  have hK (i : ℕ) : 0 < K i := Nat.mul_pos hL (Nat.add_pos_left Nat.zero_lt_one _)
  obtain ⟨Y, hY, hcode, hr⟩ := exists_grid_residualCode hp hstep hZ hK supp hcard hsupp hQ hsmall
  obtain ⟨k, hk, j, hcond⟩ := exists_condCodeEntropy_le_rate hT hb hinv hQ C hmono hexh hε
  have hle : finiteCodeSpace (C j) ≤ mΩ :=
    (le_iSup (fun i => finiteCodeSpace (C i)) j).trans (hexh.le.trans hb)
  have hC (u) : MeasurableSet {z | C j z = u} := hle _ (finiteCodeSpace_cell (C j) u)
  have hq := hμ.tendsto_empiricalBlockLaw hp hT.measurable hQ hC hY (hbase j) hcode k
    (fun u v => frontier_inter_null (hCbd j u) (frontier_forwardWord_null hT hcont hQbd k v))
  refine ⟨W, D j, Fin J, inferInstance, inferInstance, Z, Y, b j, S, d, δ, A, R, t cut,
    a, K, cut, k, _, hS, hgeom, hY, hr, hK, (hcost cut).comp hn, hq, hk, hδ, htcut.le, ?_⟩
  exact hcond.trans (mul_le_mul_of_nonneg_left (add_le_add_left hrate _) (Nat.cast_nonneg _))

end CriticalAMO
