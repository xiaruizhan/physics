module

public import AA_CenterLift
public import AA_Colored
public import AA_GaussArithmetic

/-! # Q12: the one-sided comparison for the entire spectrum -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Set Filter Chambers Gauss MeasureTheory Monodromy
open scoped Topology NNReal ENNReal

variable {δ C ε α ω : ℝ} {r : ℕ → ℝ} {q : ℕ → ℕ}

theorem compare {A : ℝ} (f : energies α → ℝ) (ha : 0 ≤ A) (hf : ∀ x, f x ∈ energies ω)
    (hb : ∀ x y : energies α, |(x:ℝ) - (y:ℝ)| ≤ 32 * (A * |f x - f y|) ^ Real.exp (-ε)) :
    spectrumDim α ≤ Real.exp ε * spectrumDim ω := by
  classical
  let g := fun x => if hx : x ∈ energies α then f ⟨x,hx⟩ else 0
  have hg (x) (hx : x ∈ energies α) : g x = f ⟨x,hx⟩ := dite_eq_left hx
  let t : ℝ≥0 := ⟨Real.exp (-ε),(Real.exp_pos _).le⟩
  let K : ℝ≥0 := ⟨32 * A ^ (t:ℝ),by positivity⟩
  have ht : 0 < t := NNReal.coe_pos.mp (Real.exp_pos _)
  have h : ColoredAt (energies α) (energies ω) K t 0 := by
    refine ⟨fun _ => true,g,fun x hx => (hg x hx).symm ▸ hf ⟨x,hx⟩,?_⟩
    intro x hx y hy _
    rw [hg x hx,hg y hy,add_zero,edist_dist,edist_dist,Real.dist_eq,Real.dist_eq,
      ENNReal.coe_nnreal_eq,ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) t.coe_nonneg,
      ← ENNReal.ofReal_mul K.coe_nonneg]
    apply ENNReal.ofReal_le_ofReal
    have he := hb ⟨x,hx⟩ ⟨y,hy⟩
    rw [Real.mul_rpow ha (abs_nonneg _),← mul_assoc] at he
    exact he
  have hle : dimension α ≤ dimension ω / t := h.dimH_le ht
  have hne := ENNReal.div_ne_top (dimension_ne_top ω) (ENNReal.coe_ne_zero.mpr ht.ne')
  have hh := ENNReal.toReal_mono hne hle
  rw [ENNReal.toReal_div,ENNReal.coe_toReal] at hh
  change (dimension α).toReal ≤ _ / Real.exp (-ε) at hh
  rwa [Real.exp_neg,div_inv_eq_mul,mul_comm] at hh

theorem Crossing.Q12 (P : Crossing δ) (hp : P.reflects α ω)
    (hα : Irrational α) (hr : Tendsto r atTop (𝓝 α))
    (hq : ∀ n, 0 < q n) (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n))
    (hs : ∀ n, SlopeControl (r n) (q n) C)
    (hδ : δ ≤ 1/8) (hc : 0 ≤ C) (he : C * δ ≤ ε) :
    spectrumDim α ≤ Real.exp ε * spectrumDim ω := by
  obtain ⟨_,f,ha,hf,hb⟩ := P.lift hp hα hr hq hη hs hδ hc he
  exact compare f ha hf hb

/-- Bounded cost is fixed before the uniform slope constant is chosen. -/
def Q10 : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (q : ℕ), 0 < q →
    IsPrimitiveRoot (root r) q → Wronskian.Arithmetic r q M → SlopeControl r q C

/-- A genuine crossing at arbitrary small scale after every eligible prefix. -/
def W12 : Prop :=
  ∀ᵐ ω ∂frequencies, ∀ δ : ℝ, 0 < δ → ∃ H : ℝ, 0 < H ∧
    ∀ i : ℕ, Gauss.step^[i] ω < H → ∃ P : Crossing δ, P.reflects (Gauss.step^[i+1] ω) ω

theorem fullTransfer (hs : Q10) (hw : W12) :
    FullTransfer sqrtCost (fun α => Typical α ∧ SqrtDigitBound α) := by
  filter_upwards [hw] with ω hω
  intro M hM ε hε
  obtain ⟨C,hC,hb⟩ := hs M hM
  let δ := min (1/8) (ε/C)
  obtain ⟨H,hH,h⟩ := hω δ (by unfold δ; positivity)
  refine ⟨H,hH,?_⟩
  intro i hi hk hg
  obtain ⟨P,hp⟩ := h i hi
  let α := Gauss.step^[i+1] ω
  let a := digitPath α
  have ha : ∀ n, 0 < a n := fun n => (hg.1.1 n).2.2.1
  have hq (n : ℕ) := (denom_data ha).positive (n+1)
  have hη (n : ℕ) : IsPrimitiveRoot (root (convergent a (n+1))) (denom a (n+1)) :=
    root_primitive (hq n) (convergent_coprime a _)
  have hr : Tendsto (fun n : ℕ => convergent a (n+1)) atTop (𝓝 α) :=
    hg.1.tendsto_convergent.comp (tendsto_add_atTop_nat 1)
  refine P.Q12 hp (hg.1.1 0).2.1 hr hq hη (fun n => hb _ _ (hq n) (hη n)
    (convergent_arithmetic ha (Nat.succ_pos _) (zero_le_one.trans hM) ?_))
      (min_le_left _ _) hC.le ?_
  · exact fun m => (hg.2.cost m).trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
  · rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)

theorem bellissard_of_Q10_W12 (hs : Q10) (hw : W12) : Bellissard :=
  bellissard_of_Q12 (ae_typical.and ae_sqrtDigitBound) (fullTransfer hs hw)

end CriticalAMO.Distortion
