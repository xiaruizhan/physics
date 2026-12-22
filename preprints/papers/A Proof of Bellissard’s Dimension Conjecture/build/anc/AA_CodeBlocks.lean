module

public import AA_CodeEntropy
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Sliding-block entropy for nonstationary finite processes

The process need not be stationary. Monotonicity of prefix entropy
allows the last windows to extend beyond N, exactly as in the sum over
all starts i < N. Thus the finite-length remainder only involves the
first k symbols.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Filter Finset Set
open scoped Topology

variable {Ω U V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype V]
  {μ : Measure Ω} {X : ℕ → Ω → V}

/-- The word of length k starting at time i. -/
def codeWindow (X : ℕ → Ω → V) (i k : ℕ) (x : Ω) : Fin k → V :=
  fun j => X (i + j.val) x

/-- The probability vector of the window, with its actual starting law. -/
def windowLaw (μ : Measure Ω) (X : ℕ → Ω → V) (i k : ℕ) (v : Fin k → V) : ℝ :=
  μ.real {x | codeWindow X i k x = v}

def blockEntropy (μ : Measure Ω) (X : ℕ → Ω → V) (i k : ℕ) : ℝ :=
  codeEntropy (windowLaw μ X i k)

/-- Joint empirical table of a time-dependent deterministic base code
and the random k-word observed at that same time. -/
def empiricalBlockLaw (μ : Measure Ω) (X : ℕ → Ω → V) (b : ℕ → U)
    (N k : ℕ) (u : U) (v : Fin k → V) : ℝ := by
  classical
  exact (∑ i ∈ Finset.range N, if u = b i then windowLaw μ X i k v else 0) / N

omit [Fintype V] in
theorem measurableSet_codeWindow (hX : ∀ i v, MeasurableSet {x | X i x = v})
    (i k : ℕ) (v : Fin k → V) : MeasurableSet {x | codeWindow X i k x = v} := by
  have he : {x | codeWindow X i k x = v} = ⋂ j : Fin k, {x | X (i + j.val) x = v j} := by
    ext x
    simp only [codeWindow, mem_iInter, mem_ofPred_eq, funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun _ => hX _ _

/-- Sum the masses of the cells of a finite code on a measurable set. -/
theorem sum_real_code_cells [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → V}
    (hS : MeasurableSet S) (hf : ∀ v, MeasurableSet {x | f x = v}) :
    (∑ v, μ.real (S ∩ {x | f x = v})) = μ.real S := by
  let D (v : V) := S ∩ {x | f x = v}
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun x hu hv => huv (Eq.trans (Eq.symm hu.2) hv.2)
  have he : (⋃ v, D v) = S := by
    ext x
    exact ⟨fun hx => by obtain ⟨v, hv⟩ := mem_iUnion.mp hx; exact hv.1,
      fun hx => mem_iUnion.mpr ⟨f x, hx, rfl⟩⟩
  exact (measureReal_iUnion_fintype (μ := μ) hd (fun v => hS.inter (hf v))).symm.trans
    (congrArg μ.real he)

theorem sum_windowLaw [IsProbabilityMeasure μ]
    (hX : ∀ i v, MeasurableSet {x | X i x = v}) (i k : ℕ) :
    ∑ v, windowLaw μ X i k v = 1 := by
  simpa [windowLaw] using sum_real_code_cells (μ := μ) MeasurableSet.univ
    (measurableSet_codeWindow hX i k)

/-- Splitting a prefix into its first i symbols and the next k symbols
identifies its law with the joint law of the corresponding windows. -/
theorem blockEntropy_joint (μ : Measure Ω) (X : ℕ → Ω → V) (i k : ℕ) :
    blockEntropy μ X 0 (i + k) =
      ∑ u : Fin i → V, codeEntropy (fun v : Fin k → V =>
        μ.real ({x | codeWindow X 0 i x = u} ∩ {x | codeWindow X i k x = v})) := by
  let e := Fin.appendEquiv (α := V) i k
  have hsplit (x : Ω) :
      e.symm (codeWindow X 0 (i+k) x) = (codeWindow X 0 i x, codeWindow X i k x) := by
    refine Prod.ext rfl ?_
    funext j
    change X (0 + (i + j.val)) x = X (i + j.val) x
    rw [Nat.zero_add]
  unfold blockEntropy codeEntropy
  rw [← e.sum_comp (fun w => Real.negMulLog (windowLaw μ X 0 (i+k) w)), Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold windowLaw
  congr 2
  ext x
  simp only [mem_ofPred_eq, mem_inter_iff, ← e.symm_apply_eq, hsplit, Prod.mk.injEq]

/-- The new block adds a nonnegative amount of entropy no larger
than its unconditional entropy at its actual starting time. -/
theorem blockEntropy_increment [IsProbabilityMeasure μ]
    (hX : ∀ i v, MeasurableSet {x | X i x = v}) (i k : ℕ) :
    blockEntropy μ X 0 i ≤ blockEntropy μ X 0 (i+k) ∧
      blockEntropy μ X 0 (i+k) ≤ blockEntropy μ X 0 i + blockEntropy μ X i k := by
  let p (u : Fin i → V) (v : Fin k → V) :=
    μ.real ({x | codeWindow X 0 i x = u} ∩ {x | codeWindow X i k x = v})
  have hp (u v) : 0 ≤ p u v := measureReal_nonneg
  have hrow (u) : (∑ v, p u v) = windowLaw μ X 0 i u :=
    sum_real_code_cells (measurableSet_codeWindow hX 0 i u) (measurableSet_codeWindow hX i k)
  have hcol (v) : (∑ u, p u v) = windowLaw μ X i k v := by
    unfold p
    simp_rw [inter_comm _ {x | codeWindow X i k x = v}]
    exact sum_real_code_cells (measurableSet_codeWindow hX i k v) (measurableSet_codeWindow hX 0 i)
  have h1 : (∑ u, ∑ v, p u v) = 1 := by simp_rw [hrow]; exact sum_windowLaw hX 0 i
  have hj : blockEntropy μ X 0 (i+k) = ∑ u, codeEntropy (p u) := blockEntropy_joint μ X i k
  rw [hj]
  constructor
  · rw [codeEntropy_chain hp]
    simp_rw [hrow]
    exact le_add_of_nonneg_right (sum_nonneg fun u _ => codeRowEntropy_nonneg (hp u))
  · have h := codeEntropy_subadditive hp h1
    simp_rw [hrow, hcol] at h
    exact h

/-- Summing over all starting offsets telescopes on a k-wide band.
Keeping all N starting points eliminates the terminal error completely. -/
theorem sliding_prefix_entropy {H : ℕ → ℝ} {G : ℕ → ℕ → ℝ}
    (hinc : ∀ i k, H i ≤ H (i+k) ∧ H (i+k) ≤ H i + G i k) (k N : ℕ) :
    k * (H N - H k) ≤ ∑ i ∈ Finset.range N, G i k := by
  have hm : Monotone H := by
    intro i j hij
    simpa only [Nat.add_sub_of_le hij] using (hinc i (j-i)).1
  have he : (∑ i ∈ Finset.range (N+k), H i) = ∑ i ∈ Finset.range (k+N), H i := by
    rw [Nat.add_comm N k]
  rw [sum_range_add, sum_range_add] at he
  calc
    _ = ∑ _ ∈ Finset.range k, (H N - H k) := by
      rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range k, (H (N+j) - H j) := by
      refine sum_le_sum fun j hj => ?_
      exact sub_le_sub (hm (Nat.le_add_right _ _)) (hm (mem_range.mp hj).le)
    _ = ∑ i ∈ Finset.range N, (H (k+i) - H i) := by
      rw [sum_sub_distrib, sum_sub_distrib]
      linarith
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      rw [Nat.add_comm k i]
      exact sub_le_iff_le_add'.mpr (hinc i k).2

/-- Finite-alphabet (E5), with explicit error H(k), independent of N. -/
theorem blockEntropy_e5 [IsProbabilityMeasure μ] (hX : ∀ i v, MeasurableSet {x | X i x = v}) (k N : ℕ) :
    k * (blockEntropy μ X 0 N - blockEntropy μ X 0 k) ≤
      ∑ i ∈ Finset.range N, blockEntropy μ X i k := by
  exact sliding_prefix_entropy (blockEntropy_increment (μ := μ) hX) k N

/-- Jointly condition on a finite deterministic base partition after
forming the empirical law. -/
theorem blockEntropy_e5_conditioned [IsProbabilityMeasure μ] (hX : ∀ i v, MeasurableSet {x | X i x = v})
    (b : ℕ → U) (k N : ℕ) :
    k * (blockEntropy μ X 0 N - blockEntropy μ X 0 k) / N ≤
      condCodeEntropy (empiricalBlockLaw μ X b N k) := by
  classical
  let p (i : ℕ) (u : U) (v : Fin k → V) := if u = b i then windowLaw μ X i k v else 0
  refine (div_le_div_of_nonneg_right (blockEntropy_e5 (μ := μ) hX k N)
    (Nat.cast_nonneg N)).trans ?_
  exact codeEntropy_le_empirical (p := p) (q := fun i => windowLaw μ X i k) (b := b)
    (fun _ _ _ => measureReal_nonneg) (fun i _ => sum_windowLaw hX i k)
    (fun i _ v => by simp [p]) (fun i _ u hu v => by simp [p, hu])

omit [Fintype U] [Fintype V] in
theorem empiricalBlockLaw_nonneg (μ : Measure Ω) (X : ℕ → Ω → V)
    (b : ℕ → U) (N k : ℕ) (u : U) (v : Fin k → V) :
    0 ≤ empiricalBlockLaw μ X b N k u v := by
  classical
  refine div_nonneg (sum_nonneg fun i _ => ?_) (Nat.cast_nonneg _)
  split
  · exact measureReal_nonneg
  · exact le_rfl

/-- Passage to any subsequential limit of the finite empirical tables.
The lower bound may come from the Frostman estimate or from an
integrated cost. No stationarity of the initial law is used. -/
theorem e5_limit_of_entropy_bound [IsProbabilityMeasure μ]
    (hX : ∀ i v, MeasurableSet {x | X i x = v})
    (b : ℕ → U) (k : ℕ) {N : ℕ → ℕ} {r : ℕ → ℝ} {L : ℝ} {q : U → (Fin k → V) → ℝ}
    (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun j => r j / N j) atTop (𝓝 L))
    (hlo : ∀ᶠ j in atTop, r j ≤ blockEntropy μ X 0 (N j))
    (hq : ∀ u v, Tendsto (fun j => empiricalBlockLaw μ X b (N j) k u v) atTop (𝓝 (q u v))) :
    k * L ≤ condCodeEntropy q := by
  have hp (j u v) := empiricalBlockLaw_nonneg μ X b (N j) k u v
  have hq0 (u v) : 0 ≤ q u v := ge_of_tendsto' (hq u v) (fun j => hp j u v)
  have hlim : Tendsto (fun j => k * (r j - blockEntropy μ X 0 k) / N j)
      atTop (𝓝 (k * L)) := by
    have h := (hr.sub ((tendsto_const_div_atTop_nhds_zero_nat (blockEntropy μ X 0 k)).comp
      hN)).const_mul (k : ℝ)
    simpa only [Function.comp_apply, sub_zero, ← sub_div, ← mul_div_assoc] using h
  refine le_of_tendsto_of_tendsto hlim (tendsto_condCodeEntropy hp hq0 hq) ?_
  filter_upwards [hlo] with j hj
  refine le_trans ?_ (blockEntropy_e5_conditioned (μ := μ) hX b k (N j))
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub hj le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- From the uniform full-word atom bound before (E5) directly to
the limiting conditional entropy lower bound for each fixed k. -/
theorem e5_limit_of_atom_cap [IsProbabilityMeasure μ] (hX : ∀ i v, MeasurableSet {x | X i x = v})
    (b : ℕ → U) (k : ℕ) {N : ℕ → ℕ} {r : ℕ → ℝ} {L : ℝ} {q : U → (Fin k → V) → ℝ}
    (hN : Tendsto N atTop atTop)
    (hr : Tendsto (fun j => r j / N j) atTop (𝓝 L))
    (hcap : ∀ᶠ j in atTop, ∀ v, windowLaw μ X 0 (N j) v ≤ Real.exp (-r j))
    (hq : ∀ u v, Tendsto (fun j => empiricalBlockLaw μ X b (N j) k u v) atTop (𝓝 (q u v))) :
    k * L ≤ condCodeEntropy q := by
  refine e5_limit_of_entropy_bound hX b k hN hr ?_ hq
  filter_upwards [hcap] with j hj
  exact le_codeEntropy_of_cap (fun _ => measureReal_nonneg) (sum_windowLaw hX 0 (N j)) hj

end CriticalAMO
