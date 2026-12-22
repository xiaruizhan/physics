module

public import AA_LowerEnvelope
public import AA_Stieltjes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The full-word mass estimate in MovingStrips §2

N+1 symbols give N consecutive transverse increments. Compare the
initial metric to transverse width only once, then telescope the log
widths. The exponential formulation includes words of zero mass.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open MeasureTheory Real Metric Filter
open scoped ENNReal

/-- A ball estimate written on logarithmic scales. -/
def FrostmanBalls {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (σ : Measure X) (s κ : ℝ) : Prop :=
  ∀ x r, σ.real (closedBall x (exp r)) ≤ exp (κ + s * r)

/-- Convert the real-line Frostman law used for the actual spectral
set. Passing from radius to diameter costs only a factor of 2^s. -/
theorem FrostmanLaw.balls {S : Set ℝ} {s : ℝ} {σ : Measure ℝ}
    (hf : FrostmanLaw S s σ) (hs : 0 ≤ s) :
    ∃ κ : ℝ, FrostmanBalls σ s κ := by
  obtain ⟨C, hC, hi⟩ := hf.2.2
  refine ⟨log (max C.toReal 1) + s * log 2, fun x r => ?_⟩
  rw [Real.closedBall_eq_Icc, measureReal_def]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hC
    (ENNReal.rpow_ne_top_of_nonneg hs ENNReal.ofReal_ne_top))
    (hi (x - exp r) (x + exp r))
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    show x + exp r - (x - exp r) = 2 * exp r by ring,
    ENNReal.toReal_ofReal (by positivity)] at h
  refine h.trans ?_
  rw [show log (max C.toReal 1) + s * log 2 + s * r =
    log (max C.toReal 1) + (log 2 + r) * s by ring,
    Real.exp_add, Real.exp_log (by positivity), Real.exp_mul, Real.exp_add,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

variable {X Ω I W : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Ω]
  {E : LowerEnvelope Ω I} {Z : ℕ → X → W} {p : ℕ → X → Ω}
  {d : ℕ → X → X → ℝ} {S : Set X} {δ A R : ℝ}

/-- Two equal consecutive symbols place the pair in the admissible
domain of (8). At positive width the pair is recorded by an index of E.
The marked endpoint is x. A and R are logarithmic comparison constants. -/
structure WordGeometry (E : LowerEnvelope Ω I) (S : Set X)
    (Z : ℕ → X → W) (p : ℕ → X → Ω) (d : ℕ → X → X → ℝ) (δ A R : ℝ) : Prop where
  initial : ∀ x ∈ S, ∀ y ∈ S, Z 0 y = Z 0 x → dist y x ≤ exp A * d 0 x y
  terminal : ∀ i x, x ∈ S → ∀ y ∈ S, Z i y = Z i x → d i x y ≤ exp R
  step : ∀ i x, x ∈ S → ∀ y ∈ S, Z i y = Z i x → Z (i+1) y = Z (i+1) x →
    0 < d i x y → d i x y ≤ exp E.B * d (i+1) x y ∧
      ∃ j, E.w j = p i x ∧ E.r j ≤ δ ∧ E.g j = log (d (i+1) x y / d i x y)

namespace WordGeometry

variable {x y : X} {N : ℕ}

/-- On the support, matching N+1 symbols forces containment in one
initial ball, with no summable distortion assumption. -/
theorem dist_le (h : WordGeometry E S Z p d δ A R) (M : ℕ)
    (hx : x ∈ S) (hy : y ∈ S)
    (hz : ∀ i : Fin (N+1), Z i.val y = Z i.val x) :
    dist y x ≤ exp (A + R - ∑ i ∈ Finset.range N,
      (E.L M (p i x) - E.B - M * δ)) := by
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist y x) with he | hp
  · exact he ▸ (exp_pos _).le
  have hz' (i) (hi : i ≤ N) : Z i y = Z i x := hz ⟨i, Nat.lt_succ_of_le hi⟩
  have h₀ := h.initial x hx y hy (hz' 0 (Nat.zero_le _))
  have hd (i : ℕ) (hi : i ≤ N) : 0 < d i x y := by
    induction i with
    | zero => exact pos_of_mul_pos_right (hp.trans_le h₀) (exp_pos A).le
    | succ i ih =>
      have hi' := Nat.le_of_succ_le hi
      have ha := ih hi'
      have hb := (h.step i x hx y hy (hz' i hi') (hz' _ hi) ha).1
      exact pos_of_mul_pos_right (ha.trans_le hb) (exp_pos _).le
  have hi (i) (hi : i ∈ Finset.range N) :
      E.L M (p i x) - E.B - M * δ ≤ log (d (i+1) x y) - log (d i x y) := by
    have hin := Finset.mem_range.mp hi
    have hpos := hd i hin.le
    obtain ⟨j, hw, hr, hg⟩ :=
      (h.step i x hx y hy (hz' i hin.le) (hz' _ hin) hpos).2
    have hl := E.le_sample M (p i x) j
    rw [hw, dist_self, zero_add, hg, Real.log_div (hd _ hin).ne' hpos.ne'] at hl
    linarith only [hl, mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have hsum := Finset.sum_le_sum hi
  rw [Finset.sum_range_sub (fun i => log (d i x y))] at hsum
  have hend := (Real.log_le_iff_le_exp (hd N le_rfl)).mpr
    (h.terminal N x hx y hy (hz' _ le_rfl))
  have hstart := Real.log_le_log hp h₀
  rw [Real.log_mul (exp_pos _).ne' (hd _ (Nat.zero_le _)).ne', log_exp] at hstart
  exact (Real.log_le_iff_le_exp hp).mp (by linarith only [hstart, hend, hsum])

variable [MeasurableSpace X] {σ : Measure X} [IsFiniteMeasure σ] {s κ : ℝ}

/-- The mass inequality at a single marked point. The other point need
only lie in S almost surely; the cylinder itself need not be measurable. -/
theorem mass_le (h : WordGeometry E S Z p d δ A R) (M N : ℕ)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hx : x ∈ S) :
    σ.real {y | ∀ i : Fin (N+1), Z i.val y = Z i.val x} ≤
      exp (-(s * (∑ i ∈ Finset.range N, (E.L M (p i x) - E.B - M * δ))
        - (κ + s * (A + R)))) := by
  let u := ∑ i ∈ Finset.range N, (E.L M (p i x) - E.B - M * δ)
  have hsub : {y | ∀ i : Fin (N+1), Z i.val y = Z i.val x} ≤ᵐ[σ]
      closedBall x (exp (A + R - u)) := by
    filter_upwards [hS] with y hy
    exact fun hz => Metric.mem_closedBall.mpr (h.dist_le M hx hy hz)
  have hle := ENNReal.toReal_mono (measure_ne_top σ _) (measure_mono_ae hsub)
  refine hle.trans ((hf x (A + R - u)).trans ?_)
  change exp _ ≤ exp (-(s * u - (κ + s * (A + R))))
  exact le_of_eq (congrArg exp (by ring))

/-- The traditional negative-log version is for positive-mass words. -/
theorem information_le (h : WordGeometry E S Z p d δ A R) (M N : ℕ)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hx : x ∈ S)
    (hp : 0 < σ.real {y | ∀ i : Fin (N+1), Z i.val y = Z i.val x}) :
    s * (∑ i ∈ Finset.range N, (E.L M (p i x) - E.B - M * δ)) - (κ + s * (A + R)) ≤
      -log (σ.real {y | ∀ i : Fin (N+1), Z i.val y = Z i.val x}) := by
  rw [le_neg]
  exact (Real.log_le_iff_le_exp hp).mpr (h.mass_le M N hS hf hx)

/-- The N-symbol form used by the entropy chain. One last increment
is not observed, and is bounded above by the cap M minus its offsets.
The resulting constant is independent of the word length. -/
theorem ae_mass_le (h : WordGeometry E S Z p d δ A R) (M : ℕ) (hN : 0 < N)
    (hS : ∀ᵐ y ∂σ, y ∈ S) (hf : FrostmanBalls σ s κ) (hs : 0 ≤ s) :
    ∀ᵐ x ∂σ, σ.real {y | ∀ i : Fin N, Z i.val y = Z i.val x} ≤
      exp (-(s * (∑ i ∈ Finset.range N, (E.L M (p i x) - E.B - M * δ))
        - (κ + s * (A + R + (M - E.B - M * δ))))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  filter_upwards [hS] with x hx
  refine (h.mass_le M n hS hf hx).trans (Real.exp_le_exp.mpr ?_)
  rw [Finset.sum_range_succ]
  linarith only [mul_le_mul_of_nonneg_left (E.le_cap M (p n x)) hs]

end WordGeometry

namespace LowerEnvelope

variable [MeasurableSpace X] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {σ : Measure X}

/-- The self-information lower bound with a length-independent offset. -/
def wordScore (E : LowerEnvelope Ω I) (p : ℕ → X → Ω)
    (s δ J : ℝ) (M N : ℕ) (x : X) : ℝ :=
  s * (∑ i ∈ Finset.range N, (E.L M (p i x) - E.B - M * δ)) - J

omit [PseudoMetricSpace X] in
theorem integrable_observation [IsFiniteMeasure σ] (E : LowerEnvelope Ω I)
    (hp : ∀ i, AEMeasurable (p i) σ) (M i : ℕ) :
    Integrable (fun x => E.L M (p i x)) σ :=
  integrable_of_le_of_le ((E.continuous M).measurable.comp_aemeasurable
    (hp i)).aestronglyMeasurable
    (Eventually.of_forall fun _ => E.nonneg _ _)
    (Eventually.of_forall fun _ => E.le_cap _ _)
    (integrable_const 0) (integrable_const (M : ℝ))

omit [PseudoMetricSpace X] in
theorem integrable_wordScore [IsFiniteMeasure σ] (E : LowerEnvelope Ω I)
    (hp : ∀ i, AEMeasurable (p i) σ) (s δ J : ℝ) (M N : ℕ) :
    Integrable (E.wordScore p s δ J M N) σ := by
  have hi (i : ℕ) : Integrable (fun x => E.L M (p i x) - E.B - M * δ) σ :=
    ((E.integrable_observation hp M i).sub (integrable_const _)).sub (integrable_const _)
  exact ((integrable_finsetSum _ (fun i _ => hi i)).const_mul s).sub (integrable_const J)

omit [PseudoMetricSpace X] in
theorem integral_wordScore [IsProbabilityMeasure σ] (E : LowerEnvelope Ω I)
    (hp : ∀ i, AEMeasurable (p i) σ) (s δ J : ℝ) (M N : ℕ) :
    (∫ x, E.wordScore p s δ J M N x ∂σ) =
      s * ((∑ i ∈ Finset.range N, ∫ x, E.L M (p i x) ∂σ) - N * (E.B + M * δ)) - J := by
  have hi (i : ℕ) : Integrable (fun x => E.L M (p i x) - (E.B + M * δ)) σ :=
    (E.integrable_observation hp M i).sub (integrable_const _)
  unfold wordScore
  simp_rw [sub_sub]
  rw [integral_sub ((integrable_finsetSum _ (fun i _ => hi i)).const_mul s)
    (integrable_const J), integral_const_mul, integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_sub (E.integrable_observation hp M _) (integrable_const _),
    integral_const, probReal_univ, one_smul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end LowerEnvelope
end CriticalAMO
