module

public import AA_ConditionalInfo
public import AA_HarperBoundary
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Conditional chain rule for finite forward orbit words -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Set Filter
open scoped MeasureTheory ENNReal Topology

variable {Ω : Type*} {b m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} {A B : Set Ω} {T : Ω → Ω} {J : ℕ} {Q : Ω → Fin J}

/-- Integrating against a conditional probability on a measurable test set
is the same as restricting to the atom, for any integrable test function
measurable with respect to the conditioning sigma-algebra. -/
theorem integrable_mul_atomProb [IsFiniteMeasure μ] (hm : m ≤ mΩ) (hA : MeasurableSet A)
    {f : Ω → ℝ} (hf : Measurable[m] f) (hi : Integrable f μ) :
    Integrable (f * atomProb μ m A) μ ∧
      ∀ s, MeasurableSet[m] s → (∫ x in s, (f * atomProb μ m A) x ∂μ) = ∫ x in s ∩ A, f x ∂μ := by
  have he : f * A.indicator (1 : Ω → ℝ) = A.indicator f := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  have hi' : Integrable (f * A.indicator (1 : Ω → ℝ)) μ := he.symm ▸ hi.indicator hA
  have h1 : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hA
  have hae := condExp_mul_of_stronglyMeasurable_left hf.stronglyMeasurable hi' h1
  refine ⟨integrable_condExp.congr hae, fun s hs => ?_⟩
  rw [atomProb, integral_congr_ae (ae_restrict_of_ae hae.symm), setIntegral_condExp hm hi' hs, he,
    setIntegral_indicator hA]

/-- On a suffix cell the joint probability is the suffix probability
times the conditional probability of the first symbol. -/
theorem atomProb_chain [IsFiniteMeasure μ]
    (hbm : b ≤ m) (hm : m ≤ mΩ) (hA : MeasurableSet A) (hB : MeasurableSet[m] B)
    (hcell : ∀ s, MeasurableSet[m] s → ∃ t, MeasurableSet[b] t ∧ s ∩ B = t ∩ B) :
    ∀ᵐ x ∂μ, x ∈ B → atomProb μ b (A ∩ B) x = atomProb μ b B x * atomProb μ m A x := by
  let p := atomProb μ b B
  let r := atomProb μ b (A ∩ B)
  let g := atomProb μ m A
  have hp : Measurable[b] p := measurable_atomProb
  have hr : Measurable[b] r := measurable_atomProb
  have hg : Measurable[m] g := measurable_atomProb
  have hp' := hp.mono hbm le_rfl
  have hr' := hr.mono hbm le_rfl
  have hB' : MeasurableSet B := hm _ hB
  have hb := le_trans hbm hm
  have hpi : Integrable p μ := integrable_condExp
  have hri : Integrable r μ := integrable_condExp
  obtain ⟨hi, hi'⟩ := integrable_mul_atomProb hm hA hp' hpi
  have hpr := (integrable_mul_atomProb hb (hA.inter hB') hp hpi).2
  have hrp := (integrable_mul_atomProb hb hB' hr hri).2
  have he : B.indicator r =ᵐ[μ] B.indicator (p * g) := by
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
      (fun _ _ _ => (hri.indicator hB').integrableOn)
      (fun _ _ _ => (hi.indicator hB').integrableOn) ?_
      ((hr'.indicator hB).aestronglyMeasurable)
      (((hp'.mul hg).indicator hB).aestronglyMeasurable)
    intro s hs _
    obtain ⟨t, ht, hst⟩ := hcell s hs
    rw [setIntegral_indicator hB', setIntegral_indicator hB', hst, hi' _ ((hbm _ ht).inter hB),
      inter_assoc, inter_comm B A, ← hpr t ht, ← hrp t ht, mul_comm r p]
  filter_upwards [he] with x hx hxb
  simpa only [indicator_of_mem hxb, Pi.mul_apply] using hx

/-- A measure-preserving map invertible on the base transports the
conditional probability of each atom. Invertibility on Ω is not needed. -/
theorem atomProb_comp [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hb : b ≤ mΩ) (hinv : b.comap T = b) (hA : MeasurableSet A) :
    (fun x => atomProb μ b A (T x)) =ᵐ[μ] atomProb μ b (T ⁻¹' A) := by
  have htb : Measurable[b,b] T := measurable_iff_comap_le.mpr hinv.le
  have hp : Measurable[b] (atomProb μ b A) := measurable_atomProb
  have hp' := hp.mono hb le_rfl
  have hi : Integrable (atomProb μ b A ∘ T) μ :=
    (hT.integrable_comp hp'.aestronglyMeasurable).mpr integrable_condExp
  have hiA : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hA
  have hpre : Integrable ((T ⁻¹' A).indicator (1 : Ω → ℝ)) μ :=
    (integrable_const _).indicator (hT.measurable hA)
  refine ae_eq_condExp_of_forall_setIntegral_eq hb hpre (fun _ _ _ => hi.integrableOn)
    ?_ ((hp.comp htb).aestronglyMeasurable)
  intro s hs _
  have hs' : MeasurableSet[b.comap T] s := by rwa [hinv]
  obtain ⟨t, ht, rfl⟩ := hs'
  have hmeas := (measurable_one.indicator hA : Measurable (A.indicator (1 : Ω → ℝ)))
  rw [← setIntegral_map (hb _ ht) hp'.aestronglyMeasurable hT.measurable.aemeasurable, hT.map_eq,
    atomProb, setIntegral_condExp hb hiA ht]
  have he := setIntegral_map (μ := μ) (hb _ ht) hmeas.aestronglyMeasurable hT.measurable.aemeasurable
  rw [hT.map_eq] at he
  refine he.trans (integral_congr_ae (ae_of_all _ (fun x => ?_)))
  exact (indicator_comp_right T (s := A) (g := (1 : Ω → ℝ))).symm

/-- The current symbol and its following n−1 symbols. -/
def forwardWord (T : Ω → Ω) (Q : Ω → Fin J) (n : ℕ) (x : Ω) : Fin n → Fin J :=
  fun i => Q (T^[i.val] x)

/-- On each fixed suffix, conditioning on the base and the suffix
reduces to conditioning on the base. This describes the generated
sigma-algebra concretely, without a choice of conditional distributions. -/
@[instance_reducible] def futureSpace (b : MeasurableSpace Ω) (T : Ω → Ω) (Q : Ω → Fin J) (n : ℕ) :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[mΩ] s ∧ ∀ w : Fin n → Fin J,
    ∃ t, MeasurableSet[b] t ∧ ∀ x, forwardWord T Q n (T x) = w → (x ∈ s ↔ x ∈ t)
  measurableSet_empty := ⟨mΩ.measurableSet_empty, fun _ =>
    ⟨∅, b.measurableSet_empty, fun _ _ => Iff.rfl⟩⟩
  measurableSet_compl := by
    intro s hs
    refine ⟨hs.1.compl, fun w => ?_⟩
    obtain ⟨t, ht, he⟩ := hs.2 w
    exact ⟨tᶜ, ht.compl, fun x hx => not_congr (he x hx)⟩
  measurableSet_iUnion := by
    intro f hf
    refine ⟨MeasurableSet.iUnion (fun i => (hf i).1), fun w => ?_⟩
    choose t ht he using fun i => (hf i).2 w
    refine ⟨⋃ i, t i, MeasurableSet.iUnion ht, fun x hx => ?_⟩
    simp only [mem_iUnion]
    exact exists_congr fun i => he i x hx

/-- At time n, the available data are the base and symbols 1 through n. -/
def futureFiltration (b : MeasurableSpace Ω) (T : Ω → Ω) (Q : Ω → Fin J) :
    Filtration ℕ mΩ where
  seq := futureSpace (mΩ := mΩ) b T Q
  le' := fun _ _ hs => hs.1
  mono' := by
    intro i j hij s hs
    refine ⟨hs.1, fun w => ?_⟩
    obtain ⟨t, ht, he⟩ := hs.2 (fun k => w (Fin.castLE hij k))
    refine ⟨t, ht, fun x hx => he x ?_⟩
    funext k
    exact congrFun hx (Fin.castLE hij k)

theorem le_futureFiltration (hb : b ≤ mΩ) (T : Ω → Ω) (Q : Ω → Fin J) (n : ℕ) :
    b ≤ futureFiltration (mΩ := mΩ) b T Q n := by
  intro s hs
  exact ⟨hb _ hs, fun _ => ⟨s, hs, fun _ _ => Iff.rfl⟩⟩

theorem measurableSet_forwardWord (hT : Measurable T)
    (hQ : ∀ a, MeasurableSet {x | Q x = a}) (n : ℕ) (w : Fin n → Fin J) :
    MeasurableSet {x | forwardWord T Q n x = w} := by
  have he : {x | forwardWord T Q n x = w} =
      ⋂ i : Fin n, (T^[i.val]) ⁻¹' {x | Q x = w i} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage, funext_iff, forwardWord]
  rw [he]
  exact MeasurableSet.iInter (fun i => (hT.iterate i.val) (hQ _))

theorem measurableSet_suffix (hT : Measurable T)
    (hQ : ∀ a, MeasurableSet {x | Q x = a}) (n : ℕ) (w : Fin n → Fin J) :
    MeasurableSet[futureFiltration (mΩ := mΩ) b T Q n]
      (T ⁻¹' {x | forwardWord T Q n x = w}) := by
  refine ⟨hT (measurableSet_forwardWord hT hQ n w), fun u => ?_⟩
  by_cases h : u = w
  · exact ⟨univ, MeasurableSet.univ, fun x hx => iff_true_intro (hx.trans h)⟩
  · exact ⟨∅, b.measurableSet_empty, fun x hx =>
      iff_false_intro (fun he => h (hx.symm.trans he))⟩

omit [MeasurableSpace Ω] in
theorem forwardWord_succ (n : ℕ) (x : Ω) :
    {y | forwardWord T Q (n+1) y = forwardWord T Q (n+1) x} =
      {y | Q y = Q x} ∩ T ⁻¹' {y | forwardWord T Q n y = forwardWord T Q n (T x)} := by
  ext y
  constructor
  · intro hy
    exact ⟨congrFun hy 0, funext fun i => congrFun hy i.succ⟩
  · rintro ⟨hy, ht⟩
    funext i
    induction i using Fin.cases with
    | zero => exact hy
    | succ j => exact congrFun ht j

/-- One-step split of the conditional probability of an observed word. -/
theorem ae_forwardWord_succ [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hb : b ≤ mΩ) (hinv : b.comap T = b) (hQ : ∀ a, MeasurableSet {x | Q x = a}) (n : ℕ) :
    ∀ᵐ x ∂μ, atomProb μ b {y | forwardWord T Q (n+1) y = forwardWord T Q (n+1) x} x =
      atomProb μ b {y | forwardWord T Q n y = forwardWord T Q n (T x)} (T x) *
        observedAtomProb μ (futureFiltration b T Q n) Q x := by
  let F := futureFiltration (mΩ := mΩ) b T Q
  let B (w : Fin n → Fin J) := {y | forwardWord T Q n y = w}
  have hcell (w : Fin n → Fin J) (s) (hs : MeasurableSet[F n] s) :
      ∃ t, MeasurableSet[b] t ∧ s ∩ T ⁻¹' B w = t ∩ T ⁻¹' B w := by
    obtain ⟨t, ht, he⟩ := hs.2 w
    refine ⟨t, ht, ?_⟩
    ext y
    exact ⟨fun h => ⟨(he y h.2).mp h.1, h.2⟩, fun h => ⟨(he y h.2).mpr h.1, h.2⟩⟩
  have hmain (w : Fin n → Fin J) (a : Fin J) := atomProb_chain (μ := μ)
    (le_futureFiltration hb T Q n) (F.le n) (hQ a) (measurableSet_suffix hT.measurable hQ n w)
      (hcell w)
  have hmove (w : Fin n → Fin J) := atomProb_comp hT hb hinv
    (measurableSet_forwardWord hT.measurable hQ n w)
  filter_upwards [ae_all_iff.mpr (fun w => ae_all_iff.mpr (hmain w)), ae_all_iff.mpr hmove]
    with x hx hxt
  rw [forwardWord_succ, hxt (forwardWord T Q n (T x))]
  exact hx (forwardWord T Q n (T x)) (Q x) rfl

omit [MeasurableSpace Ω] in
theorem reverseInfoSum_succ {G : ℕ → Ω → ℝ} (n : ℕ) (x : Ω) :
    reverseInfoSum T G (n+1) x = reverseInfoSum T G n (T x) + G n x := by
  unfold reverseInfoSum
  rw [Finset.sum_range_succ']
  simp only [Nat.add_sub_cancel, Function.iterate_zero_apply, Function.iterate_succ_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show n - (i + 1) = n - 1 - i by omega]

/-- The exact conditional chain rule at every word length, simultaneously
outside a single null set. -/
theorem ae_forwardWord_chain [IsFiniteMeasure μ] (hT : MeasurePreserving T μ μ)
    (hb : b ≤ mΩ) (hinv : b.comap T = b) (hQ : ∀ a, MeasurableSet {x | Q x = a}) :
    ∀ᵐ x ∂μ, ∀ n, atomProb μ b {y | forwardWord T Q n y = forwardWord T Q n x} x =
      Real.exp (-reverseInfoSum T (fun j => conditionalInfo μ (futureFiltration b T Q j) Q) n x) := by
  refine ae_all_iff.mpr fun n => ?_
  induction n with
  | zero =>
    filter_upwards with x
    have he : {y | forwardWord T Q 0 y = forwardWord T Q 0 x} = univ :=
      eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
    rw [he, atomProb, indicator_univ]
    simp [reverseInfoSum]
    exact congrFun (condExp_const hb (1 : ℝ)) x
  | succ n ih =>
    let F := futureFiltration (mΩ := mΩ) b T Q
    filter_upwards [ae_forwardWord_succ hT hb hinv hQ n, hT.quasiMeasurePreserving.ae ih,
      ae_exp_neg_conditionalInfo (μ := μ) (F.le n) hQ] with x hx hx' he
    rw [hx, hx', reverseInfoSum_succ, neg_add, Real.exp_add, he]


variable {W Y : Type*} [mW : MeasurableSpace W] [MeasurableSpace Y]
  {ν : Measure W} {ρ : W → Measure Y} {ι : W → Y → Ω} {p : Ω → W}

/-- Restricting the disintegration to a base set uses only support on
the right fiber, not any invariance of the fiber measures. -/
theorem FiberDecomposition.preimage_inter (hd : FiberDecomposition μ ν ρ ι) (hp : Measurable p)
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w)
    (hA : MeasurableSet A) {s : Set W} (hs : MeasurableSet s) :
    μ ((p ⁻¹' s) ∩ A) = ∫⁻ w in s, ρ w (ι w ⁻¹' A) ∂ν := by
  rw [(hd _ ((hp hs).inter hA)).2, ← lintegral_indicator hs]
  apply lintegral_congr_ae
  filter_upwards [hfib] with w hw
  by_cases hws : w ∈ s
  · rw [indicator_of_mem hws]
    apply measure_congr
    filter_upwards [hw] with z hz
    simp only [mem_preimage, mem_inter_iff, hz, hws, true_and]
  · rw [indicator_of_notMem hws, ← measure_empty (μ := ρ w)]
    apply measure_congr
    filter_upwards [hw] with z hz
    simp [hz, hws]

theorem FiberDecomposition.measurePreserving (hd : FiberDecomposition μ ν ρ ι)
    (hp : Measurable p) (hρ : ∀ᵐ w ∂ν, IsProbabilityMeasure (ρ w))
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w) : MeasurePreserving p μ ν := by
  refine ⟨hp, Measure.ext fun s hs => ?_⟩
  have he := hd.preimage_inter hp hfib MeasurableSet.univ hs
  rw [inter_univ] at he
  rw [Measure.map_apply hp hs, he]
  have h1 : (fun w => ρ w (ι w ⁻¹' univ)) =ᵐ[ν] fun _ => 1 := by
    filter_upwards [hρ] with w hw
    let _ := hw
    simp
  rw [lintegral_congr_ae (ae_restrict_of_ae h1)]
  simp

/-- Identify each measurable set's fiber mass with the conditional
probability given the base. No standard Borel or regularity assumption
is needed once the disintegration is supplied. -/
theorem FiberDecomposition.ae_atomProb [IsFiniteMeasure μ]
    (hd : FiberDecomposition μ ν ρ ι) (hp : Measurable p)
    (hρ : ∀ᵐ w ∂ν, IsProbabilityMeasure (ρ w))
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w) (hA : MeasurableSet A) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, ρ w (ι w ⁻¹' A) =
      ENNReal.ofReal (atomProb μ (mW.comap p) A (ι w z)) := by
  have hmp := hd.measurePreserving hp hρ hfib
  obtain ⟨hm, he⟩ := hd A hA
  have hfin : ∀ᵐ w ∂ν, ρ w (ι w ⁻¹' A) < ∞ := by
    filter_upwards [hρ] with w hw
    let _ := hw
    exact measure_lt_top _ _
  let g (w : W) := (ρ w (ι w ⁻¹' A)).toReal
  have hgi : Integrable g ν :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (he ▸ measure_ne_top μ A)
  have hgm : Measurable g := hm.ennreal_toReal
  have hgm' : Measurable[mW.comap p] (g ∘ p) :=
    hgm.comp (measurable_iff_comap_le.mpr le_rfl)
  have hgi' := (hmp.integrable_comp hgm.aestronglyMeasurable).mpr hgi
  have hiA : Integrable (A.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hA
  have heq : g ∘ p =ᵐ[μ] atomProb μ (mW.comap p) A := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hp.comap_le hiA
      (fun _ _ _ => hgi'.integrableOn) ?_ hgm'.aestronglyMeasurable
    rintro _ ⟨s, hs, rfl⟩ _
    rw [integral_indicator_one hA, measureReal_restrict_apply hA, inter_comm A,
      Measure.real_def, hd.preimage_inter hp hfib hA hs]
    have hmap := setIntegral_map (μ := μ) hs hgm.aestronglyMeasurable hp.aemeasurable
    rw [hmp.map_eq] at hmap
    exact hmap.symm.trans (integral_toReal hm.aemeasurable (ae_restrict_of_ae hfin))
  filter_upwards [hd.ae_fiber heq, hfib, hfin] with w hw hfw hwfin
  filter_upwards [hw, hfw] with z hz hz'
  rw [← hz, Function.comp_apply, hz', ENNReal.ofReal_toReal hwfin.ne]

variable {X Z : Type*} [EMetricSpace X] [PseudoMetricSpace Z]
  {π : W → Y → X} {u : W → ℕ → Y → Z} {v : W → ℕ → X → Z} {q : W → ℕ → Z → Fin J}

/-- The entropy of a finite grid given the base and the infinite future. -/
def relativeGridEntropy (μ : Measure Ω) (b : MeasurableSpace Ω) (T : Ω → Ω) (Q : Ω → Fin J) : ℝ :=
  ∫ x, conditionalInfo (mΩ := mΩ) μ (⨆ n, futureFiltration (mΩ := mΩ) b T Q n) Q x ∂μ

omit [PseudoMetricSpace Z] in
/-- The word masses of the actual fiber laws satisfy the exact conditional
chain rule, including the empty word. Coding need only hold almost surely. -/
theorem FiberDecomposition.ae_orbitWord_chain [IsFiniteMeasure μ]
    (hd : FiberDecomposition μ ν ρ ι) (hp : Measurable p)
    (hρ : ∀ᵐ w ∂ν, IsProbabilityMeasure (ρ w))
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w)
    (hT : MeasurePreserving T μ μ) (hinv : (mW.comap p).comap T = mW.comap p)
    (hQ : ∀ a, MeasurableSet {x | Q x = a})
    (hcode : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, ∀ i, q w i (u w i z) = Q (T^[i] (ι w z))) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, ∀ n,
      ρ w {z' | orbitWord (u w) (q w) n z' = orbitWord (u w) (q w) n z} =
        ENNReal.ofReal (Real.exp (-reverseInfoSum T
          (fun j => conditionalInfo μ (futureFiltration (mW.comap p) T Q j) Q) n (ι w z))) := by
  have hchain := hd.ae_fiber (ae_forwardWord_chain hT hp.comap_le hinv hQ)
  have hatom (n : ℕ) (a : Fin n → Fin J) := hd.ae_atomProb hp hρ hfib
    (measurableSet_forwardWord hT.measurable hQ n a)
  filter_upwards [hchain, hcode, ae_all_iff.mpr fun n => ae_all_iff.mpr (hatom n)] with w hw hc ha
  have hatom' := ae_all_iff.mpr fun n => ae_all_iff.mpr (ha n)
  have hwords : ∀ᵐ z ∂ρ w, ∀ n, orbitWord (u w) (q w) n z = forwardWord T Q n (ι w z) := by
    filter_upwards [hc] with z hz n
    exact funext fun i => hz i.val
  filter_upwards [hw, hwords, hatom'] with z hz hword hz' n
  rw [← hz n, ← hz' n (forwardWord T Q n (ι w z))]
  apply measure_congr
  filter_upwards [hwords] with y hy
  simp only [mem_preimage, mem_ofPred_eq, hword, hy]

/-- The remaining coding and boundary data for a partition Q. The
information functions and word mass estimates are not inputs. -/
def AmbientGrid (μ : Measure Ω) (ν : Measure W) (ρ : W → Measure Y) (ι : W → Y → Ω)
    (T : Ω → Ω) (p : Ω → W) (π : W → Y → X) (u : W → ℕ → Y → Z)
    (v : W → ℕ → X → Z) (Q : Ω → Fin J) (χ : ℝ) : Prop :=
  (∀ a, MeasurableSet {x | Q x = a}) ∧
  ∃ (q : W → ℕ → Z → Fin J) (S : ℕ → Set Ω) (δ : ℕ → ℝ),
    (∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, ∀ i, q w i (u w i z) = Q (T^[i] (ι w z))) ∧
    (∀ l, 0 < δ l) ∧ (∀ l, MeasurableSet (S l)) ∧
    Tendsto (fun l => μ.real (S l)) atTop (𝓝 0) ∧
    ∀ᵐ w ∂ν,
      (∀ l i z, T^[i] (ι w z) ∉ S l → ∀ y, dist (u w i z) y < 3 * δ l →
        q w i (u w i z) = q w i y) ∧
      ∀ l ε τ n, 0 < ε → 0 < τ → τ < 1 / 4 →
        MeasurableSet {z | OrbitGoodAt (ρ w) (π w) (u w) (v w) (q w)
          (fun n z => boundaryVisits T (S l) n (ι w z))
          (relativeGridEntropy μ (mW.comap p) T Q - ε) (χ + ε) τ (δ l) n z}

/-- A grid built from an ambient partition satisfies all one-step
information, convergence and chain-rule requirements of (H4). -/
theorem FiberDecomposition.conditionalGrid [IsFiniteMeasure μ] {χ : ℝ}
    (hd : FiberDecomposition μ ν ρ ι) (hp : Measurable p)
    (hρ : ∀ᵐ w ∂ν, IsProbabilityMeasure (ρ w))
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w)
    (hT : MeasurePreserving T μ μ) (hinv : (mW.comap p).comap T = mW.comap p)
    (hg : AmbientGrid μ ν ρ ι T p π u v Q χ) :
    ConditionalGrid μ ν ρ ι T π u v J (relativeGridEntropy μ (mW.comap p) T Q) χ := by
  obtain ⟨hQ, q, S, δ, hcode, hδ, hS, hs, hgeom⟩ := hg
  let F := futureFiltration (mΩ := mΩ) (mW.comap p) T Q
  refine ⟨q, fun j => conditionalInfo μ (F j) Q, conditionalInfo μ (⨆ j, F j) Q, S, δ,
    fun j => (integrable_conditionalInfo (μ := μ) (F.le j) hQ).aemeasurable,
    integrable_conditionalInfo (iSup_le F.le) hQ, rfl,
    ae_all_iff.mpr fun j => ae_conditionalInfo_nonneg (F.le j) hQ,
    ae_tendsto_conditionalInfo F hQ, hδ, hS, hs, ?_⟩
  filter_upwards [hd.ae_orbitWord_chain hp hρ hfib hT hinv hQ hcode, hgeom] with w hw hwg
  refine ⟨?_, hwg⟩
  filter_upwards [hw] with z hz
  exact .of_forall fun n => (hz n).le

/-- The conditional grid inputs follow from boundary geometry and
approximation of the target entropy by ambient finite partitions. -/
theorem FiberDecomposition.conditionalGridInputs [IsFiniteMeasure μ] {χ h : ℝ}
    (hd : FiberDecomposition μ ν ρ ι) (hp : Measurable p)
    (hρ : ∀ᵐ w ∂ν, IsProbabilityMeasure (ρ w))
    (hfib : ∀ᵐ w ∂ν, ∀ᵐ z ∂ρ w, p (ι w z) = w)
    (hT : MeasurePreserving T μ μ) (hinv : (mW.comap p).comap T = mW.comap p)
    {L : ℕ → ℕ} {P : (j : ℕ) → Ω → Fin (L j)} (hL : ∀ j, 0 < L j)
    (hl : Tendsto (fun j => relativeGridEntropy μ (mW.comap p) T (P j)) atTop (𝓝 h))
    (hg : ∀ j, AmbientGrid μ ν ρ ι T p π u v (P j) χ) :
    ConditionalGridInputs μ ν ρ ι T π u v h χ := by
  exact ⟨L, fun j => relativeGridEntropy μ (mW.comap p) T (P j), hL, hl,
    fun j => hd.conditionalGrid hp hρ hfib hT hinv (hg j)⟩

end CriticalAMO
