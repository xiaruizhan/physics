module

public import AA_CodeBlocks
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite residual codes for the tail in (E5)

No countable entropy is used. The truncated word together with a finite
auxiliary code determines the original word. Only the auxiliary code's
log-cardinality is lost, even for point-dependent information bounds.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Finset
open scoped Topology

variable {Ω U V W : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype V]
  {μ : Measure Ω} {g : Ω → ℝ} {X : ℕ → Ω → V} {Z : ℕ → Ω → W} {N : ℕ}

/-- Entropy of the auxiliary alphabet is at most log of its size. -/
theorem codeEntropy_le_log_card [Nonempty V] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (h1 : (∑ v, p v) = 1) : codeEntropy p ≤ Real.log (Fintype.card V) := by
  let K : ℝ := Fintype.card V
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have h := sum_le_sum (s := univ) (fun v _ =>
    Real.negMulLog_le_one_sub_self (mul_nonneg hK.le (hp v)))
  simp_rw [Real.negMulLog_mul] at h
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, ← mul_sum, h1, one_mul, mul_one] at h
  change Real.negMulLog K + K * codeEntropy p ≤ K - K at h
  rw [Real.negMulLog, neg_mul] at h
  exact le_of_mul_le_mul_left (by linarith : K * codeEntropy p ≤ K * Real.log K) hK

/-- A variable pointwise lower bound on self-information yields a lower
bound on entropy after integration. Null atoms are handled separately. -/
theorem integral_le_codeEntropy_of_atom_bound [IsFiniteMeasure μ] {f : Ω → V}
    (hf : ∀ v, MeasurableSet {x | f x = v}) (hg : Integrable g μ)
    (hcap : ∀ᵐ x ∂μ, μ.real {y | f y = f x} ≤ Real.exp (-g x)) :
    (∫ x, g x ∂μ) ≤ codeEntropy (fun v => μ.real {x | f x = v}) := by
  classical
  let S (v : V) := {x | f x = v}
  let F (v : V) := (S v).indicator g
  have hsum (x : Ω) : (∑ v, F v x) = g x := by
    rw [sum_eq_single (f x)]
    · exact Set.indicator_of_mem (show x ∈ S (f x) from rfl) _
    · exact fun v _ hv => Set.indicator_of_notMem (show x ∉ S v from Ne.symm hv) _
    · simp
  calc
    _ = ∫ x, ∑ v, F v x ∂μ := by simp_rw [hsum]
    _ = ∑ v, ∫ x, F v x ∂μ := integral_finsetSum _ fun v _ => hg.indicator (hf v)
    _ ≤ _ := by
      refine sum_le_sum fun v _ => ?_
      change (∫ x, (S v).indicator g x ∂μ) ≤ Real.negMulLog (μ.real (S v))
      rw [integral_indicator (show MeasurableSet (S v) from hf v)]
      rcases (measureReal_nonneg (μ := μ) (s := S v)).eq_or_lt with hz | hpos
      · rw [setIntegral_measure_zero _ ((measureReal_eq_zero_iff).mp hz.symm), ← hz,
          Real.negMulLog_zero]
      calc
        _ ≤ ∫ _x in S v, -Real.log (μ.real (S v)) ∂μ := by
          refine setIntegral_mono_on_ae hg.integrableOn (integrable_const _).integrableOn (hf v) ?_
          filter_upwards [hcap] with x hx (hxv : f x = v)
          rw [hxv] at hx
          linarith [(Real.log_le_iff_le_exp hpos).mpr hx]
        _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_neg, Real.negMulLog, neg_mul]

/-- If an auxiliary finite coordinate separates a coarse code's fine
atoms, its log-cardinality bounds the worst possible entropy loss. -/
theorem integral_sub_log_card_le_codeEntropy [IsProbabilityMeasure μ] {f : Ω → V} {r : Ω → U} [Nonempty U]
    (hf : ∀ v, MeasurableSet {x | f x = v}) (hr : ∀ u, MeasurableSet {x | r x = u})
    (hg : Integrable g μ)
    (hcap : ∀ᵐ x ∂μ, μ.real {y | f y = f x ∧ r y = r x} ≤ Real.exp (-g x)) :
    (∫ x, g x ∂μ) - Real.log (Fintype.card U) ≤ codeEntropy (fun v => μ.real {x | f x = v}) := by
  let P (x : Ω) := (f x, r x)
  let p (v : V) (u : U) := μ.real ({x | f x = v} ∩ {x | r x = u})
  have hP (w : V × U) : MeasurableSet {x | P x = w} := by
    simp only [P, Prod.ext_iff]
    exact (hf w.1).inter (hr w.2)
  have hp (v u) : 0 ≤ p v u := measureReal_nonneg
  have hrow (v) : (∑ u, p v u) = μ.real {x | f x = v} := sum_real_code_cells (hf v) hr
  have h1 : (∑ v, ∑ u, p v u) = 1 := by
    simp_rw [hrow]
    simpa using sum_real_code_cells (μ := μ) MeasurableSet.univ hf
  have h2 : (∑ u, ∑ v, p v u) = 1 := by rwa [sum_comm]
  have hcap' : ∀ᵐ x ∂μ, μ.real {y | P y = P x} ≤ Real.exp (-g x) := by
    simpa only [P, Prod.mk.injEq] using hcap
  have hi := integral_le_codeEntropy_of_atom_bound hP hg hcap'
  rw [codeEntropy, Fintype.sum_prod_type] at hi
  simp only [P, Prod.mk.injEq] at hi
  have hle := codeEntropy_subadditive hp h1
  have hcard := codeEntropy_le_log_card (p := fun u => ∑ v, p v u)
    (fun u => sum_nonneg fun v _ => hp v u) h2
  simp_rw [hrow] at hle
  exact sub_le_iff_le_add.mpr (hi.trans (hle.trans (add_le_add_right hcard _)))

/-- Alphabet needed to recover the discarded symbol at each time.
Above the cutoff we allow K i possibilities. Below it none are lost. -/
def tailCard (a K : ℕ → ℕ) (A i : ℕ) : ℕ := if A < a i then K i else 1

def tailCost (a K : ℕ → ℕ) (A N : ℕ) : ℝ :=
  ∑ i ∈ range N, if A < a i then Real.log (K i) else 0

/-- Extra finite labels sufficient for reconstructing the original
symbol from its truncation. The symbols themselves may be countable.
The reconstruction property need only hold on typical pairs. -/
structure ResidualCode (μ : Measure Ω) (X : ℕ → Ω → V) (Z : ℕ → Ω → W) (m : ℕ → ℕ) where
  label : ∀ i, Ω → Fin (m i)
  measurable : ∀ i u, MeasurableSet {x | label i x = u}
  separates : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ i, X i y = X i x → label i y = label i x → Z i y = Z i x

theorem tailCard_pos {a K : ℕ → ℕ} {A : ℕ} (hK : ∀ i, 0 < K i) (i : ℕ) :
    0 < tailCard a K A i := by
  unfold tailCard
  split
  · exact hK i
  · exact Nat.zero_lt_one

/-- The exact logarithm of the product alphabet size is the sum of the
logarithmic costs restricted to the tail digits. -/
theorem log_card_residual {a K : ℕ → ℕ} {A N : ℕ} (hK : ∀ i, 0 < K i) :
    Real.log (Fintype.card (∀ i : Fin N, Fin (tailCard a K A i.val))) = tailCost a K A N := by
  classical
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod, tailCost, ← Fin.sum_univ_eq_sum_range]
  · refine sum_congr rfl fun i _ => ?_
    by_cases h : A < a i.val <;> simp [tailCard, h]
  · intro i _
    rw [Fintype.card_fin]
    exact (Nat.cast_pos.mpr (tailCard_pos hK _)).ne'

/-- The full fine word need not define a finite alphabet. Combine the
truncated window with all auxiliary labels, then discard those labels
at a cost bounded by the digit tail. -/
theorem ResidualCode.integral_sub_tailCost_le [IsProbabilityMeasure μ] {a K : ℕ → ℕ} {A : ℕ}
    (hX : ∀ i v, MeasurableSet {x | X i x = v})
    (R : ResidualCode μ X Z (tailCard a K A)) (hK : ∀ i, 0 < K i)
    (hg : Integrable g μ)
    (hcap : ∀ᵐ x ∂μ, μ.real {y | ∀ i : Fin N, Z i.val y = Z i.val x} ≤ Real.exp (-g x)) :
    (∫ x, g x ∂μ) - tailCost a K A N ≤ blockEntropy μ X 0 N := by
  let U := ∀ i : Fin N, Fin (tailCard a K A i.val)
  let r (x : Ω) : U := fun i => R.label i.val x
  have hU : Nonempty U := ⟨fun i => ⟨0, tailCard_pos hK _⟩⟩
  have hr (u : U) : MeasurableSet {x | r x = u} := by
    have he : {x | r x = u} = ⋂ i : Fin N, {x | R.label i.val x = u i} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, r]
      exact ⟨fun h => congrFun h, fun h => funext h⟩
    rw [he]
    exact MeasurableSet.iInter fun i => R.measurable i.val _
  rw [← log_card_residual hK]
  refine integral_sub_log_card_le_codeEntropy (measurableSet_codeWindow hX 0 N) hr hg ?_
  filter_upwards [hcap, R.separates] with x hx hs
  refine le_trans ?_ hx
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  apply measure_mono_ae
  filter_upwards [hs] with y hy hxy i
  rcases hxy with ⟨hw, hr'⟩
  apply hy i.val _ (congrFun hr' i)
  simpa only [codeWindow, Nat.zero_add] using congrFun hw i

/-- Combine the variable word cost, digit truncation and (E5), then
pass to the limiting finite table. Both costs can vary with the chosen
subsequence. -/
theorem ResidualCode.e5_limit [IsProbabilityMeasure μ] {a K : ℕ → ℕ} {A k : ℕ}
    (hX : ∀ i v, MeasurableSet {x | X i x = v}) (b : ℕ → U)
    (R : ResidualCode μ X Z (tailCard a K A)) (hK : ∀ i, 0 < K i)
    {n : ℕ → ℕ} {G : ℕ → Ω → ℝ} {L τ : ℝ} {q : U → (Fin k → V) → ℝ}
    (hn : Tendsto n atTop atTop)
    (hG : ∀ᶠ j in atTop, Integrable (G j) μ)
    (hcap : ∀ᶠ j in atTop, ∀ᵐ x ∂μ,
      μ.real {y | ∀ i : Fin (n j), Z i.val y = Z i.val x} ≤ Real.exp (-G j x))
    (hL : Tendsto (fun j => (∫ x, G j x ∂μ) / n j) atTop (𝓝 L))
    (hτ : Tendsto (fun j => tailCost a K A (n j) / n j) atTop (𝓝 τ))
    (hq : ∀ u v, Tendsto (fun j => empiricalBlockLaw μ X b (n j) k u v) atTop (𝓝 (q u v))) :
    k * (L - τ) ≤ condCodeEntropy q := by
  have hl : Tendsto (fun j => ((∫ x, G j x ∂μ) - tailCost a K A (n j)) / n j)
      atTop (𝓝 (L - τ)) := by simpa only [sub_div] using hL.sub hτ
  refine e5_limit_of_entropy_bound hX b k hn hl ?_ hq
  filter_upwards [hG, hcap] with j hj h
  exact R.integral_sub_tailCost_le hX hK hj h

private theorem exists_tail_label {s : Finset W} {a K : ℕ → ℕ} {A i : ℕ}
    (hk : 0 < K i) (hs : s.card ≤ K i) :
    ∃ f : W → Fin (tailCard a K A i), A < a i → Set.InjOn f (s : Set W) := by
  classical
  have hpos : 0 < tailCard a K A i := by
    unfold tailCard
    split
    · exact hk
    · exact Nat.zero_lt_one
  let z : Fin (tailCard a K A i) := ⟨0, hpos⟩
  by_cases h : A < a i
  · have hcard : Fintype.card s ≤ Fintype.card (Fin (tailCard a K A i)) := by
      simpa [tailCard, h] using hs
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun w => if hw : w ∈ s then e ⟨w, hw⟩ else z, fun _ => ?_⟩
    intro w hw u hu he
    have he' : e ⟨w, hw⟩ = e ⟨u, hu⟩ := by simpa [show w ∈ s from hw, show u ∈ s from hu] using he
    exact congrArg Subtype.val (e.injective he')
  exact ⟨fun _ => z, fun ha => (h ha).elim⟩

omit [Fintype V] in
/-- A countable original alphabet with finite support at each time
admits residual labels. Small digits need no labels because the coarse
code already distinguishes the original symbols there. -/
theorem exists_residualCode_of_finite_support [Countable W] {a K : ℕ → ℕ} {A : ℕ}
    (hZ : ∀ i w, MeasurableSet {x | Z i x = w}) (hK : ∀ i, 0 < K i)
    (s : ℕ → Finset W) (hs : ∀ i, (s i).card ≤ K i)
    (hsupp : ∀ᵐ x ∂μ, ∀ i, Z i x ∈ s i)
    (hsmall : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ i, a i ≤ A → X i y = X i x → Z i y = Z i x) :
    Nonempty (ResidualCode μ X Z (tailCard a K A)) := by
  classical
  choose f hf using fun i => exists_tail_label (a := a) (K := K) (A := A) (s := s i)
    (hK i) (hs i)
  refine ⟨⟨fun i x => f i (Z i x), ?_, ?_⟩⟩
  · intro i u
    have he : {x | f i (Z i x) = u} = ⋃ w : {w // f i w = u}, {x | Z i x = w.val} := by
      ext x
      constructor
      · exact fun hx => Set.mem_iUnion.mpr ⟨⟨Z i x, hx⟩, rfl⟩
      · intro hx
        obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hx
        exact (congrArg (f i) (show Z i x = w.val from hw)).trans w.property
    rw [he]
    exact MeasurableSet.iUnion fun w => hZ i _
  · filter_upwards [hsmall, hsupp] with x hx hxs
    filter_upwards [hx, hsupp] with y hy hys i he he'
    rcases lt_or_ge A (a i) with h | h
    · exact hf i h (hys i) (hxs i) he'
    · exact hy i h he

end CriticalAMO
