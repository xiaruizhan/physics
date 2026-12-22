module

public import AA_SmallDivisor
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.Ring

/-! # Removing the scalar factor in Unitary §13.2

For a rotation with subexponential small divisors, dividing the n-th
Taylor coefficient by η^n - 1 does not decrease the convergence radius.
The zero-th coefficient is set to zero. The analytic input is a germ;
its constant term is the only compatibility condition.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Cohomology
open Filter MeasureTheory
open scoped Topology ENNReal NNReal Real

def rotation (h : ℝ) : ℂ := Circle.exp (2 * π * h)

@[simp] theorem norm_rotation (h : ℝ) : ‖rotation h‖ = 1 := Circle.norm_coe _

variable {h : ℝ}

/-- For irrational frequencies (U40) implies the exponential lower
bound. Irrationality excludes the exceptional Lean value log 0 = 0. -/
theorem smallDivisor_of_U40 (hi : Irrational h) (hu : Gauss.U40 h) :
    Gauss.SmallDivisor h := by
  intro ε hε
  filter_upwards [hu.eventually (lt_mem_nhds (neg_lt_zero.mpr hε)),
    eventually_gt_atTop 0] with n hn hn0
  refine (Real.le_log_iff_exp_le (Gauss.chord_pos hi hn0)).mp ?_
  rw [norm_sub_rev]
  exact ((lt_div_iff₀ (Nat.cast_pos.mpr hn0 : 0 < (n : ℝ))).mp hn).le

/-- A single resonance would force infinitely many exact resonances. -/
theorem nonresonant (hs : Gauss.SmallDivisor h) {n : ℕ} (hn : 0 < n) :
    rotation h ^ n - 1 ≠ 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hs 1 one_pos)
  have hp : 0 < ‖1 - rotation h ^ (n * N)‖ :=
    (Real.exp_pos _).trans_le (hN _ (Nat.le_mul_of_pos_left N hn))
  intro he
  rw [pow_mul, sub_eq_zero.mp he, one_pow, sub_self, norm_zero] at hp
  exact lt_irrefl _ hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The zero mode is normalized by Lean's convention that 0⁻¹ = 0. -/
def solveSeries (h : ℝ) (p : FormalMultilinearSeries ℂ ℂ E) :
    FormalMultilinearSeries ℂ ℂ E :=
  fun n => (rotation h ^ n - 1)⁻¹ • p n

/-- On any smaller disc the geometric decay absorbs the divisor. -/
theorem radius_le (hs : Gauss.SmallDivisor h) (p : FormalMultilinearSeries ℂ ℂ E) :
    p.radius ≤ (solveSeries h p).radius := by
  by_contra! hlt
  obtain ⟨r, hlo, hhi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  obtain ⟨a, ha, C, hc, hb⟩ := p.norm_mul_pow_le_mul_pow_of_lt_radius hhi
  refine hlo.not_ge ((solveSeries h p).le_radius_of_eventually_le C ?_)
  filter_upwards [hs (-Real.log a) (neg_pos.mpr (Real.log_neg ha.1 ha.2))] with n hn
  have hd : a ^ n ≤ ‖rotation h ^ n - 1‖ := by
    rw [neg_neg, mul_comm, Real.exp_natCast_mul, Real.exp_log ha.1, norm_sub_rev] at hn
    exact hn
  have hp := (pow_pos ha.1 n).trans_le hd
  rw [solveSeries, norm_smul, norm_inv, mul_assoc, inv_mul_le_iff₀ hp, mul_comm _ C]
  exact (hb n).trans (mul_le_mul_of_nonneg_left hd hc.le)

theorem solveSeries_term (hs : Gauss.SmallDivisor h)
    {p : FormalMultilinearSeries ℂ ℂ E} (hp : ∀ v, p 0 v = 0) (z : ℂ) (n : ℕ) :
    solveSeries h p n (fun _ => rotation h * z) - solveSeries h p n (fun _ => z) =
      p n (fun _ => z) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [solveSeries, hp]
  have he : p n (fun _ => rotation h * z) = rotation h ^ n • p n (fun _ => z) := by
    simpa only [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (p n).map_smul_univ (fun _ => rotation h) (fun _ => z)
  have ha (v : E) : rotation h ^ n • v - v = (rotation h ^ n - 1) • v := by
    rw [sub_smul, one_smul]
  rw [solveSeries, smul_apply, smul_apply, he, ← smul_sub, ha,
    inv_smul_smul₀ (nonresonant hs (Nat.pos_of_ne_zero hn))]

variable [CompleteSpace E] {p : FormalMultilinearSeries ℂ ℂ E} {f : ℂ → E} {r : ℝ≥0∞}

/-- The explicit series solves the equation throughout the original
open disc. This also works with values in a complex Banach space. -/
theorem solve_onBall (hs : Gauss.SmallDivisor h) (hf : HasFPowerSeriesOnBall f p 0 r)
    (h₀ : f 0 = 0) :
    HasFPowerSeriesOnBall (solveSeries h p).sum (solveSeries h p) 0 r ∧
    (solveSeries h p).sum 0 = 0 ∧
    ∀ z ∈ Metric.eball (0 : ℂ) r,
      (solveSeries h p).sum (rotation h * z) - (solveSeries h p).sum z = f z := by
  have hle := hf.r_le.trans (radius_le hs p)
  have hq := ((solveSeries h p).hasFPowerSeriesOnBall
    (hf.r_pos.trans_le hle)).mono hf.r_pos hle
  refine ⟨hq, ?_, fun z hz => ?_⟩
  · rw [← hq.coeff_zero (fun _ => 0)]
    simp [solveSeries]
  · have hrz : rotation h * z ∈ Metric.eball (0 : ℂ) r := by
      simpa only [Metric.mem_eball, edist_dist, dist_zero_right, norm_mul, norm_rotation,
        one_mul] using hz
    have hsum := (hq.hasSum hrz).sub (hq.hasSum hz)
    have hsum' := hf.hasSum hz
    rw [zero_add, zero_add] at hsum
    rw [zero_add] at hsum'
    exact hsum.unique (hsum'.congr_fun
      (solveSeries_term hs (fun v => (hf.coeff_zero v).trans h₀) z))

/-- The analytic germ formulation, without a chosen Taylor series. -/
theorem solve (hs : Gauss.SmallDivisor h) (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) :
    ∃ μ : ℂ → E, AnalyticAt ℂ μ 0 ∧ μ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), μ (rotation h * z) - μ z = f z := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨hq, hzero, he⟩ := solve_onBall hs hp h₀
  exact ⟨_, hq.analyticAt, hzero, eventually_of_mem (Metric.eball_mem_nhds _ hp.r_pos) he⟩

theorem solve_of_U40 (hi : Irrational h) (hu : Gauss.U40 h)
    (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = 0) :
    ∃ μ : ℂ → E, AnalyticAt ℂ μ 0 ∧ μ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), μ (rotation h * z) - μ z = f z :=
  solve (smallDivisor_of_U40 hi hu) hf h₀

variable {g : ℂ → ℂ}

/-- The logarithm is only taken near the value g(0) = 1. -/
theorem solve_exp (hs : Gauss.SmallDivisor h) (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 1) :
    ∃ μ : ℂ → ℂ, AnalyticAt ℂ μ 0 ∧ μ 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), μ (rotation h * z) - μ z = Complex.log (g z) ∧
        Complex.exp (μ (rotation h * z)) = g z * Complex.exp (μ z) := by
  have hlog := hg.clog (by rw [h₀]; exact Complex.one_mem_slitPlane)
  obtain ⟨μ, hμ, hz, he⟩ := solve hs hlog (by rw [h₀, Complex.log_one])
  refine ⟨μ, hμ, hz, ?_⟩
  filter_upwards [he, hg.continuousAt.eventually_ne (h₀.trans_ne one_ne_zero)] with z hEq hn
  refine ⟨hEq, (div_eq_iff (Complex.exp_ne_zero _)).mp ?_⟩
  rw [← Complex.exp_sub, hEq, Complex.exp_log hn]

/-- The scalar gauge and its reciprocal are analytic at the origin. -/
theorem solve_mul (hs : Gauss.SmallDivisor h) (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 1) :
    ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ AnalyticAt ℂ (fun z => (D z)⁻¹) 0 ∧
      D 0 = 1 ∧ (∀ z, D z ≠ 0) ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), D (rotation h * z) = g z * D z := by
  obtain ⟨μ, hμ, hz, he⟩ := solve_exp hs hg h₀
  refine ⟨fun z => Complex.exp (μ z), hμ.cexp', ?_, by simp [hz],
    fun z => Complex.exp_ne_zero _, he.mono fun _ hEq => hEq.2⟩
  exact hμ.cexp'.inv (Complex.exp_ne_zero _)

omit [CompleteSpace E] in
/-- Explicitly remove the two reciprocal factors in §13.2. The column
equations live on a punctured neighborhood because the second has a pole.
The reciprocal column rescalings are analytic even at the origin. -/
theorem normalize_columns (hs : Gauss.SmallDivisor h)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 1) {u v : ℂ → E} {M : ℂ → E →ₗ[ℂ] E}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      M z (u z) = (-z / g z) • u (rotation h * z) ∧
      M z (v z) = (-g z / z) • v (rotation h * z)) :
    ∃ D : ℂ → ℂ, D 0 = 1 ∧ (∀ z, D z ≠ 0) ∧
      AnalyticAt ℂ (fun z => (D z)⁻¹ • u z) 0 ∧ AnalyticAt ℂ (fun z => D z • v z) 0 ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        M z ((D z)⁻¹ • u z) = (-z) • ((D (rotation h * z))⁻¹ • u (rotation h * z)) ∧
        M z (D z • v z) = (-1 / z) • (D (rotation h * z) • v (rotation h * z)) := by
  obtain ⟨D, hD, hinv, hz, hn, hmul⟩ := solve_mul hs hg h₀
  refine ⟨D, hz, hn, hinv.smul hu, hD.smul hv, ?_⟩
  filter_upwards [he, hmul.filter_mono nhdsWithin_le_nhds] with z hM hDz
  constructor
  · rw [map_smul, hM.1, smul_smul, smul_smul, hDz, mul_inv, div_eq_mul_inv]
    congr 1
    ring
  · rw [map_smul, hM.2, smul_smul, smul_smul, hDz]
    congr 1
    ring

/-- The full-measure set is independent of the input germs. -/
theorem ae_all_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ,
    (∀ f : ℂ → ℂ, AnalyticAt ℂ f 0 → f 0 = 0 →
      ∃ μ : ℂ → ℂ, AnalyticAt ℂ μ 0 ∧ μ 0 = 0 ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), μ (rotation (Gauss.step^[i] x) * z) - μ z = f z) ∧
    (∀ g : ℂ → ℂ, AnalyticAt ℂ g 0 → g 0 = 1 →
      ∃ D : ℂ → ℂ, AnalyticAt ℂ D 0 ∧ AnalyticAt ℂ (fun z => (D z)⁻¹) 0 ∧
        D 0 = 1 ∧ (∀ z, D z ≠ 0) ∧
        ∀ᶠ z in 𝓝 (0 : ℂ), D (rotation (Gauss.step^[i] x) * z) = g z * D z) := by
  filter_upwards [Gauss.ae_smallDivisor_tails] with x hx i
  exact ⟨fun _ => solve (hx i), fun _ => solve_mul (hx i)⟩

end CriticalAMO.Cohomology
