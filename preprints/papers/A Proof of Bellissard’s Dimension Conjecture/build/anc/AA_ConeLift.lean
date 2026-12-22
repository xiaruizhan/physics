module

public import AA_ConeLimit
public import AA_Periodic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Lift finite positive matrix laws to phase × unit directions

Real rank-one data are normalized individually. The squared lengths become
the masses; one common positive scalar then normalizes the whole law.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConeLift

open Matrix MeasureTheory ConePositive
open Tangent (Mat)
open ConeLimit (atom)
open scoped NNReal ENNReal

abbrev Dir := {p : ℝ × ℝ // p.1^2 + p.2^2 = 1}

def u (d : Dir) : ℝ := d.val.1
def v (d : Dir) : ℝ := d.val.2

theorem cu : Continuous u := continuous_subtypeVal.fst
theorem cv : Continuous v := continuous_subtypeVal.snd
theorem hu : Measurable u := cu.measurable
theorem hv : Measurable v := cv.measurable
theorem unit (d : Dir) : u d ^ 2 + v d ^ 2 = 1 := d.property

def axis : Dir := ⟨(1, 0), by simp⟩
instance : Nonempty Dir := ⟨axis⟩

theorem closed_dir : IsClosed {p : ℝ × ℝ | p.1^2 + p.2^2 = 1} :=
  isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

instance : CompactSpace Dir := by
  apply (isCompact_iff_compactSpace (s := {p : ℝ × ℝ | p.1^2 + p.2^2 = 1})).mp
  refine (isCompact_Icc (a := ((-1, -1) : ℝ × ℝ)) (b := (1, 1))).of_isClosed_subset
    closed_dir ?_
  intro p hp
  change p.1^2 + p.2^2 = 1 at hp
  change (-1 ≤ p.1 ∧ -1 ≤ p.2) ∧ p.1 ≤ 1 ∧ p.2 ≤ 1
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

instance : PolishSpace Dir := closed_dir.polishSpace

variable {k : ℝ} {x y : ℂ}

theorem frame_surjective (h : RealPlane k x y) :
    ∃ a b : ℝ, x = fx k a b ∧ y = fx k b a := by
  have hp := add_pos (r_pos k) zero_lt_one
  have hi := congrArg Complex.im h.1
  have hj := congrArg Complex.im h.2
  simp at hi hj
  have hre (a b) : (fx k a b).re = (r k + 1) * a := by simp [fx]
  have him (a b) : (fx k a b).im = k * b := by simp [fx]
  refine ⟨x.re / (r k + 1), y.re / (r k + 1), ?_, ?_⟩
  · apply Complex.ext
    · rw [hre, mul_div_cancel₀ _ hp.ne']
    · rw [him, ← mul_div_assoc, eq_div_iff hp.ne']; linarith only [hi]
  · apply Complex.ext
    · rw [hre, mul_div_cancel₀ _ hp.ne']
    · rw [him, ← mul_div_assoc, eq_div_iff hp.ne']; linarith only [hj]

private theorem normalize_vec (a b : ℝ) : ∃ (d : Dir) (w : ℝ), a = w * u d ∧ b = w * v d := by
  by_cases h : a^2 + b^2 = 0
  · obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
    exact ⟨axis, 0, by simp [sq_eq_zero_iff.mp ha], by simp [sq_eq_zero_iff.mp hb]⟩
  let w := Real.sqrt (a^2 + b^2)
  have hw : w ≠ 0 := (Real.sqrt_pos.mpr
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne (Ne.symm h))).ne'
  have hm : (a/w)^2 + (b/w)^2 = 1 := by
    rw [div_pow, div_pow, ← add_div, show w^2 = _ from Real.sq_sqrt
      (add_nonneg (sq_nonneg a) (sq_nonneg b)), div_self h]
  exact ⟨⟨(a/w, b/w), hm⟩, w, (mul_div_cancel₀ a hw).symm, (mul_div_cancel₀ b hw).symm⟩

theorem rank_normalize (h : RealPlane k x y) :
    ∃ (d : Dir) (w : ℝ≥0), rankJ x y = (w : ℂ) • atom k u v d := by
  obtain ⟨a, b, rfl, rfl⟩ := frame_surjective h
  obtain ⟨d, w, ha, hb⟩ := normalize_vec a b
  refine ⟨d, ⟨w^2, sq_nonneg _⟩, ?_⟩
  change _ = ((w^2 : ℝ) : ℂ) • atom k u v d
  rw [ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [atom, rankJ, fx] <;> ring

theorem positive_split {A : Mat} (h : Positive k A) :
    ∃ (d e : Dir) (a b : ℝ≥0), A = (a : ℂ) • atom k u v d + (b : ℂ) • atom k u v e := by
  obtain ⟨x,y,z,w,h₁,h₂,h₃⟩ := h
  obtain ⟨d,a,ha⟩ := rank_normalize h₁
  obtain ⟨e,b,hb⟩ := rank_normalize h₂
  exact ⟨d,e,a,b,by rw [h₃, ha, hb]⟩

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : ℕ} {p : ℕ → α} {A : α → Mat}

private def piece (x : α) (d e : Dir) (a b : ℝ≥0) : Measure (α × Dir) :=
  a • Measure.dirac (x,d) + b • Measure.dirac (x,e)

private theorem piece_integrable (f : α × Dir → ℂ) (x : α) (d e : Dir) (a b : ℝ≥0) :
    Integrable f (piece x d e a b) :=
  (integrable_dirac (by simp)).smul_measure_nnreal.add_measure
    (integrable_dirac (by simp)).smul_measure_nnreal

private theorem integrate_piece (x : α) (d e : Dir) (a b : ℝ≥0) (B : α → Mat) :
    (∫ t, (atom k u v t.2 * B t.1).trace ∂piece x d e a b) =
      (((a : ℂ) • atom k u v d + (b : ℂ) • atom k u v e) * B x).trace := by
  unfold piece
  rw [integral_add_measure (integrable_dirac (by simp)).smul_measure_nnreal
      (integrable_dirac (by simp)).smul_measure_nnreal,
    integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
  simp only [add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul,
    NNReal.smul_def, Complex.real_smul]

private theorem exists_raw (hp : ∀ᵐ x ∂Periodic.law q p, Positive k (A x))
    (hn : ¬ A =ᵐ[Periodic.law q p] 0) :
    ∃ ρ : Measure (α × Dir), IsFiniteMeasure ρ ∧ ρ Set.univ ≠ 0 ∧ ∀ B : α → Mat,
      (∫ t, (atom k u v t.2 * B t.1).trace ∂ρ) =
        ∫ x, (A x * B x).trace ∂Periodic.law q p := by
  have hsplit (i : ℕ) : ∃ (d e : Dir) (a b : ℝ≥0), i < q →
      A (p i) = (a : ℂ) • atom k u v d + (b : ℂ) • atom k u v e := by
    by_cases hi : i < q
    · obtain ⟨d,e,a,b,h⟩ := positive_split (Periodic.ae_law.mp hp i hi)
      exact ⟨d,e,a,b,fun _ => h⟩
    · exact ⟨axis,axis,0,0,fun h => (hi h).elim⟩
  choose d e a b hab using hsplit
  let m (i : ℕ) := piece (p i) (d i) (e i) (a i) (b i)
  refine ⟨∑ i ∈ Finset.range q, m i, ?_, ?_, ?_⟩
  · unfold m piece
    infer_instance
  · rw [_root_.sum_apply]
    intro hz
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => show 0 ≤ m i Set.univ from
      zero_le)).mp hz
    apply hn
    apply Periodic.ae_law.mpr
    intro i hi
    have hm := he i (Finset.mem_range.mpr hi)
    simp [m, piece] at hm
    rw [hab i hi, hm.1, hm.2]
    simp
  · intro B
    have hint (i : ℕ) : Integrable (fun t : α × Dir => (atom k u v t.2 * B t.1).trace) (m i) :=
      piece_integrable _ _ _ _ _ _
    rw [integral_finsetSum_measure (fun i _ => hint i), Periodic.integrate]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hab i (Finset.mem_range.mp hi)]
    exact integrate_piece _ _ _ _ _ _

/-- All tests have the same positive normalization. No measurability assumption on
the test is needed: both sides are integrals against finitely supported laws. -/
theorem exists_lift (hp : ∀ᵐ x ∂Periodic.law q p, Positive k (A x))
    (hn : ¬ A =ᵐ[Periodic.law q p] 0) :
    ∃ (ρ : ProbabilityMeasure (α × Dir)) (c : ℝ), 0 < c ∧ ∀ B : α → Mat,
      (∫ t, (atom k u v t.2 * B t.1).trace ∂(ρ : Measure (α × Dir))) =
        (c : ℂ) * ∫ x, (A x * B x).trace ∂Periodic.law q p := by
  obtain ⟨ν, hν, hnν, hpair⟩ := exists_raw hp hn
  have hf := measure_ne_top ν Set.univ
  let m := (ν Set.univ)⁻¹
  have hnorm : IsProbabilityMeasure (m • ν) := by
    constructor
    rw [_root_.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hnν hf
  refine ⟨⟨m • ν, hnorm⟩, m.toReal, ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hf)
    (ENNReal.inv_ne_top.mpr hnν), fun B => ?_⟩
  change (∫ t, (atom k u v t.2 * B t.1).trace ∂m • ν) = _
  rw [integral_smul_measure, Complex.real_smul, hpair]

end CriticalAMO.ConeLift
