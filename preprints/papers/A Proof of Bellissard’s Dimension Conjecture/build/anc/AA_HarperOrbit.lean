module

public import AA_HarperProjection
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory Metric Filter
open scoped ENNReal Topology

variable {X Y Z : Type*} [EMetricSpace X] [MeasurableSpace Y] [PseudoMetricSpace Z]
  {μ : Measure Y} {π : Y → X} {u : ℕ → Y → Z} {v : ℕ → X → Z} {h χ : ℝ}

/-- Tracking (H1); convergence alone is sufficient at the coding stage. -/
def OrbitTracking (μ : Measure Y) (π : Y → X) (u : ℕ → Y → Z) (v : ℕ → X → Z) : Prop :=
  ∀ᵐ z ∂μ, Tendsto (fun i => dist (u i z) (v i (π z))) atTop (𝓝 0)

/-- Only projected points need to be compared in (H3). -/
def OrbitShadow (π : Y → X) (v : ℕ → X → Z) (b δ : ℝ) (n : ℕ) (z : Y) : Prop :=
  ∀ z', edist (π z') (π z) ≤ ENNReal.ofReal (Real.exp (-b * n)) →
    ∀ i : Fin n, dist (v i (π z)) (v i (π z')) < δ

def OrbitNeighborhoods (μ : Measure Y) (π : Y → X) (v : ℕ → X → Z) (χ : ℝ) : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᵐ z ∂μ, ∀ᶠ n in atTop, OrbitShadow π v (χ + ε) δ n z

/-- The word in the original orbit, not the orbit of its projection. -/
def orbitWord {J : ℕ} (u : ℕ → Y → Z) (q : ℕ → Z → Fin J) (n : ℕ) (z : Y) :
    Fin n → Fin J := fun i => q i (u i z)

def OrbitCodeMass {J : ℕ} (μ : Measure Y) (u : ℕ → Y → Z) (q : ℕ → Z → Fin J)
    (a : ℝ) (n : ℕ) (z : Y) : Prop :=
  μ {z' | orbitWord u q n z' = orbitWord u q n z} ≤ ENNReal.ofReal (Real.exp (-a * n))

/-- A center is good at a single time if it satisfies all four estimates. -/
def OrbitGoodAt {J : ℕ} (μ : Measure Y) (π : Y → X) (u : ℕ → Y → Z) (v : ℕ → X → Z)
    (q : ℕ → Z → Fin J) (D : ∀ n, Y → Finset (Fin n)) (a b τ δ : ℝ) (n : ℕ) (z : Y) : Prop :=
  dist (u n z) (v n (π z)) < δ ∧ OrbitShadow π v b δ n z ∧
  ((D n z).card : ℝ) ≤ τ * n ∧ OrbitCodeMass μ u q a n z

/-- Grid inputs: boundary visits, the upper bounds on individual
conditional code masses in (H4), and measurability of the good events.
Outside the boundary visits the symbol is stable on a ball of radius
three times the orbit tolerance. -/
def OrbitGridData (μ : Measure Y) (π : Y → X) (u : ℕ → Y → Z) (v : ℕ → X → Z)
    (h χ : ℝ) : Prop :=
  ∃ (J : ℕ → ℕ) (H : ℕ → ℝ), (∀ j, 0 < J j) ∧ Tendsto H atTop (𝓝 h) ∧
    ∀ j ε τ, 0 < ε → 0 < τ → τ < 1 / 4 →
      ∃ (q : ℕ → Z → Fin (J j)) (D : ∀ n, Y → Finset (Fin n)) (δ : ℝ),
        0 < δ ∧
        (∀ n z (i : Fin n), i ∉ D n z → ∀ w, dist (u i z) w < 3 * δ →
          q i (u i z) = q i w) ∧
        (∀ᵐ z ∂μ, ∀ᶠ n in atTop, ((D n z).card : ℝ) ≤ τ * n) ∧
        (∀ᵐ z ∂μ, ∀ᶠ n in atTop, OrbitCodeMass μ u q (H j - ε) n z) ∧
        ∀ n, MeasurableSet {z | OrbitGoodAt μ π u v q D (H j - ε) (χ + ε) τ δ n z}

def OrbitProjectionBounds (μ : Measure Y) (π : Y → X) (u : ℕ → Y → Z) (v : ℕ → X → Z)
    (h χ : ℝ) : Prop :=
  OrbitTracking μ π u v ∧ OrbitNeighborhoods μ π v χ ∧ OrbitGridData μ π u v h χ

/-- The initial part and boundary visits together bound all errors,
even if the two sets overlap. -/
theorem hammingDist_le_prefix_add_card {n J m : ℕ} {x y : Fin n → Fin J}
    {D : Finset (Fin n)} (hok : ∀ i : Fin n, m ≤ i.val → i ∉ D → x i = y i) :
    hammingDist x y ≤ m + D.card := by
  let I := Finset.univ.filter (fun i : Fin n => i.val < m)
  have hI : I.card ≤ m := by
    rw [← Finset.card_range m]
    exact Finset.card_le_card_of_injOn Fin.val
      (fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) Fin.val_injective.injOn
  unfold hammingDist
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_union_le I D).trans
    (Nat.add_le_add_right hI _))
  intro i hi
  by_cases hi' : i.val < m
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩))
  · exact Finset.mem_union.mpr (Or.inr (by
      by_contra hn
      exact (Finset.mem_filter.mp hi).2 (hok i (le_of_not_gt hi') hn)))

/-- Derive the Hamming estimate from orbit tracking (H1), neighborhoods
(H3), and typical boundary and code estimates. The common starting
times for pairs of points come from a countable union of good sets. -/
theorem hammingProjectionBounds_of_orbit
    (hc : OrbitProjectionBounds μ π u v h χ) : HammingProjectionBounds μ π h χ := by
  obtain ⟨htrack, hshadow, J, H, hJ, hH, hgrids⟩ := hc
  refine ⟨J, H, hJ, hH, ?_⟩
  intro j ε τ hε hτ hτ'
  obtain ⟨q, D, δ, hδ, hstable, hvisit, hcode, hmeas⟩ := hgrids j ε τ hε hτ hτ'
  let Good := OrbitGoodAt μ π u v q D (H j - ε) (χ + ε) τ δ
  let G := fun m : ℕ => {z | ∀ n, m ≤ n → Good n z}
  refine ⟨orbitWord u q, G, ?_, ?_, ?_⟩
  · intro m
    simp only [G, ofPred_forall]
    exact MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ => hmeas n
  · filter_upwards [htrack, hshadow ε δ hε hδ, hvisit, hcode] with z ht hs hv hc
    exact mem_iUnion.mpr (eventually_atTop.1
      ((ht.eventually (gt_mem_nhds hδ)).and (hs.and (hv.and hc))))
  intro m n hmn z hz
  obtain ⟨-, hs, hv, hc⟩ := hz n hmn
  refine ⟨hc, ?_⟩
  intro z' hz' hclose
  have hdiff : hammingDist (orbitWord u q n z) (orbitWord u q n z') ≤ m + (D n z).card := by
    refine hammingDist_le_prefix_add_card fun i hi hi' => hstable n z i hi' (u i z') ?_
    have ht := (hz i hi).1
    have ht' := (hz' i hi).1
    have hmid := hs z' hclose i
    calc
      _ ≤ dist (u i z) (v i (π z)) + dist (v i (π z)) (v i (π z')) +
          dist (v i (π z')) (u i z') :=
        (dist_triangle _ (v i (π z')) _).trans
          (add_le_add_left (dist_triangle _ (v i (π z)) _) _)
      _ < 3 * δ := by rw [dist_comm (v i (π z')) (u i z')]; linarith
  exact (Nat.cast_le.mpr hdiff).trans (by rw [Nat.cast_add]; exact add_le_add_right hv _)

end CriticalAMO
