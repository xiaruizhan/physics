module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From nearby model tangents to real secants (LeafRigidity §6)

The model relation records admissible tuples (frequency, horizontal
coordinate, height, slope). In the application the models are rational
center graphs. All hypotheses are local to a single lifted chart.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set Filter
open scoped Topology NNReal

variable {M : ℝ → ℝ → ℝ → ℝ → Prop} {L : ℝ≥0} {h x y c : ℝ}

/-- Only convergent sequences of admissible tangent slopes are tested. -/
def UniqueModelTangent (M : ℝ → ℝ → ℝ → ℝ → Prop) (h x y c : ℝ) : Prop :=
  ∀ {r u z s : ℕ → ℝ} {d : ℝ}, (∀ n, M (r n) (u n) (z n) (s n)) →
    Tendsto r atTop (𝓝 h) → Tendsto u atTop (𝓝 x) → Tendsto z atTop (𝓝 y) →
    Tendsto s atTop (𝓝 d) → d = c

/-- Only the interval between these two heights matters. No derivative
is required at either endpoint, nor is a particular orientation fixed. -/
structure SecantModelOn (M : ℝ → ℝ → ℝ → ℝ → Prop) (L : ℝ≥0)
    (r : ℝ) (g : ℝ → ℝ) (a b : ℝ) : Prop where
  lip : LipschitzOnWith L g (uIcc a b)
  diff : DifferentiableOn ℝ g (uIoo a b)
  tangent : ∀ z ∈ uIoo a b, M r (g z) z (deriv g z)

/-- Mean value in a common chart, allowing either order of the heights. -/
theorem SecantModelOn.exists_tangent {r a b : ℝ} {g : ℝ → ℝ}
    (hm : SecantModelOn M L r g a b) (hne : a ≠ b) :
    ∃ z ∈ uIoo a b, M r (g z) z (slope g a b) := by
  have hex : ∃ z ∈ uIoo a b, deriv g z = slope g a b := by
    have hc := hm.lip.continuousOn
    have hd := hm.diff
    rcases lt_or_gt_of_ne hne with hab | hba
    · rw [uIcc_of_le hab.le] at hc
      rw [uIoo_of_lt hab] at hd ⊢
      exact exists_deriv_eq_slope' g hab hc hd
    · rw [uIcc_of_ge hba.le] at hc
      rw [uIoo_of_gt hba] at hd ⊢
      rw [slope_comm]
      exact exists_deriv_eq_slope' g hba hc hd
  obtain ⟨z, hz, he⟩ := hex
  exact ⟨z, hz, he ▸ hm.tangent z hz⟩

/-- A compact interval containing all model slopes. -/
theorem SecantModelOn.slope_mem {r a b : ℝ} {g : ℝ → ℝ}
    (hm : SecantModelOn M L r g a b) (hne : a ≠ b) :
    slope g a b ∈ Icc (-(L : ℝ)) (L : ℝ) := by
  have hd := hm.lip.dist_le_mul b right_mem_uIcc a left_mem_uIcc
  rw [Real.dist_eq, Real.dist_eq] at hd
  rw [mem_Icc, ← abs_le, slope_def_field, abs_div]
  exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne.symm))).mpr hd

/-- A common bound and uniqueness of all possible tangent limits force
convergence, not just uniqueness conditional on convergence. -/
theorem UniqueModelTangent.tendsto {r u z s : ℕ → ℝ}
    (hu : UniqueModelTangent M h x y c)
    (hmodel : ∀ n, M (r n) (u n) (z n) (s n))
    (hb : ∀ n, s n ∈ Icc (-(L : ℝ)) (L : ℝ))
    (hr : Tendsto r atTop (𝓝 h)) (hx : Tendsto u atTop (𝓝 x))
    (hy : Tendsto z atTop (𝓝 y)) : Tendsto s atTop (𝓝 c) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨d, _, ψ, hψ, hd⟩ := isCompact_Icc.tendsto_subseq
    (x := s ∘ φ) (fun n => hb (φ n))
  have hφψ := hφ.comp hψ.tendsto_atTop
  have he := hu (r := r ∘ φ ∘ ψ) (u := u ∘ φ ∘ ψ) (z := z ∘ φ ∘ ψ)
    (s := s ∘ φ ∘ ψ) (fun n => hmodel (φ (ψ n))) (hr.comp hφψ) (hx.comp hφψ)
    (hy.comp hφψ) hd
  exact ⟨ψ, he ▸ hd⟩

/-- If the heights coalesce, the mean value points converge to the
specified point. Convergence at just one endpoint is enough. -/
theorem UniqueModelTangent.tendsto_model_slopes {r a b : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hu : UniqueModelTangent M h x y c)
    (hm : ∀ n, SecantModelOn M L (r n) (g n) (a n) (b n))
    (hne : ∀ n, a n ≠ b n) (hr : Tendsto r atTop (𝓝 h))
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop (𝓝 y))
    (hx : Tendsto (fun n => g n (a n)) atTop (𝓝 x)) :
    Tendsto (fun n => slope (g n) (a n) (b n)) atTop (𝓝 c) := by
  choose z hz ht using fun n => (hm n).exists_tangent (hne n)
  have hzlim : Tendsto z atTop (𝓝 y) := by
    intro s hs
    change ∀ᶠ n in atTop, z n ∈ s
    filter_upwards [tendsto_smallSets_iff.mp (ha.uIcc hb) s hs] with n hn
    exact hn (uIoo_subset_uIcc_self (hz n))
  have hxlim : Tendsto (fun n => g n (z n)) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_dist hx (squeeze_zero (fun n => dist_nonneg) (fun n =>
      (hm n).lip.dist_le_mul _ left_mem_uIcc _ (uIoo_subset_uIcc_self (hz n))) ?_)
    simpa only [dist_self, mul_zero] using (ha.dist hzlim).const_mul (L : ℝ)
  exact hu.tendsto ht (fun n => (hm n).slope_mem (hne n)) hr hxlim hzlim

/-- Transfer the conclusion to the actual secants. Both approximation
errors must be small *relative to the separation in height*. The two
horizontal coordinates `u n`, `v n` can come from different graphs as
`n` varies, but the same model `g n` approximates both for each `n`. -/
theorem UniqueModelTangent.tendsto_secants_of_relative_error
    {r a b u v : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
    (hu : UniqueModelTangent M h x y c)
    (hm : ∀ n, SecantModelOn M L (r n) (g n) (a n) (b n))
    (hne : ∀ n, a n ≠ b n) (hr : Tendsto r atTop (𝓝 h))
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop (𝓝 y))
    (hx : Tendsto u atTop (𝓝 x))
    (he₁ : Tendsto (fun n => (g n (a n) - u n) / (b n - a n)) atTop (𝓝 0))
    (he₂ : Tendsto (fun n => (g n (b n) - v n) / (b n - a n)) atTop (𝓝 0)) :
    Tendsto (fun n => (v n - u n) / (b n - a n)) atTop (𝓝 c) := by
  have hxg : Tendsto (fun n => g n (a n)) atTop (𝓝 x) := by
    have hl := (he₁.mul (hb.sub ha)).add hx
    rw [zero_mul, zero_add] at hl
    refine hl.congr' (Eventually.of_forall fun n => ?_)
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (hne n).symm), sub_add_cancel]
  have hs := hu.tendsto_model_slopes hm hne hr ha hb hxg
  have ht := (hs.sub he₂).add he₁
  rw [sub_zero, add_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  rw [slope_def_field]
  ring

/-- Approximation on a *single* segment. The same model graph and the
same parameter are used at both endpoints. No uniform modulus in either
frequency or graph label is part of this condition. -/
def ModelSecantApprox (M : ℝ → ℝ → ℝ → ℝ → Prop) (L : ℝ≥0)
    (β u v a b : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (r : ℝ) (g : ℝ → ℝ), SecantModelOn M L r g a b ∧
    |r - β| ≤ δ ∧ |g a - u| ≤ δ ∧ |g b - v| ≤ δ

/-- (K9), slope version: the true frequency and graph may vary at
every step. The second horizontal limit is automatic from the hypotheses. -/
theorem UniqueModelTangent.tendsto_secants
    {β a b u v : ℕ → ℝ}
    (hu : UniqueModelTangent M h x y c)
    (happrox : ∀ n, ModelSecantApprox M L (β n) (u n) (v n) (a n) (b n))
    (hne : ∀ n, a n ≠ b n) (hβ : Tendsto β atTop (𝓝 h))
    (ha : Tendsto a atTop (𝓝 y)) (hb : Tendsto b atTop (𝓝 y))
    (hx : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => (v n - u n) / (b n - a n)) atTop (𝓝 c) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let δ := fun n => min (ε n) (ε n * |b n - a n|)
  have hd (n : ℕ) : 0 < |b n - a n| := abs_pos.mpr (sub_ne_zero.mpr (hne n).symm)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have hδ (n : ℕ) : 0 < δ n := lt_min (he n) (mul_pos (he n) (hd n))
  choose r g hm hr hg₁ hg₂ using fun n => happrox n (δ n) (hδ n)
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hrlim : Tendsto r atTop (𝓝 h) := by
    refine tendsto_of_tendsto_of_dist hβ (squeeze_zero (fun _ => dist_nonneg) ?_ he₀)
    intro n
    rw [dist_comm, Real.dist_eq]
    exact (hr n).trans (min_le_left _ _)
  have herr (e : ℕ → ℝ) (h : ∀ n, |e n| ≤ δ n) :
      Tendsto (fun n => e n / (b n - a n)) atTop (𝓝 0) := by
    refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
      (squeeze_zero (fun _ => abs_nonneg _) ?_ he₀)
    intro n
    rw [Function.comp_apply, abs_div]
    exact (div_le_iff₀ (hd n)).mpr ((h n).trans (min_le_right _ _))
  exact hu.tendsto_secants_of_relative_error hm hne hrlim ha hb hx
    (herr (fun n => g n (a n) - u n) hg₁) (herr (fun n => g n (b n) - v n) hg₂)

/-- Fix one graph and one endpoint. No prior differentiability or
continuity assumption on the true graph is needed at the center. -/
theorem UniqueModelTangent.hasDerivAt {f : ℝ → ℝ}
    (hu : UniqueModelTangent M h (f y) y c)
    (happrox : ∀ᶠ z in 𝓝[≠] y, ModelSecantApprox M L h (f y) (f z) y z) :
    HasDerivAt f c y := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_iff_seq_tendsto]
  intro z hz
  obtain ⟨hzlim, hne⟩ := tendsto_nhdsWithin_iff.mp hz
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hz.eventually happrox).and hne)
  refine (tendsto_add_atTop_iff_nat N).mp ?_
  simp only [Function.comp_apply, slope_def_field]
  exact hu.tendsto_secants (β := fun _ => h) (a := fun _ => y) (b := fun n => z (n + N))
    (u := fun _ => f y) (v := fun n => f (z (n + N)))
    (fun n => (hN _ (Nat.le_add_left N n)).1)
    (fun n => Ne.symm (hN _ (Nat.le_add_left N n)).2)
    tendsto_const_nhds tendsto_const_nhds (hzlim.comp (tendsto_add_atTop_nat N)) tendsto_const_nhds

/-- Continuity of the actual slopes across varying marked graphs. At
each point use a separately chosen secant; differentiability need not
have a uniform modulus. -/
theorem UniqueModelTangent.tendsto_derivatives
    {β a d : ℕ → ℝ} {f : ℕ → ℝ → ℝ}
    (hu : UniqueModelTangent M h x y c)
    (happrox : ∀ n, ∀ᶠ z in 𝓝[≠] (a n),
      ModelSecantApprox M L (β n) (f n (a n)) (f n z) (a n) z)
    (hd : ∀ n, HasDerivAt (f n) (d n) (a n))
    (hβ : Tendsto β atTop (𝓝 h)) (ha : Tendsto a atTop (𝓝 y))
    (hx : Tendsto (fun n => f n (a n)) atTop (𝓝 x)) :
    Tendsto d atTop (𝓝 c) := by
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have he₀ : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex : ∀ n, ∃ z : ℝ, ModelSecantApprox M L (β n) (f n (a n)) (f n z) (a n) z ∧
      z ≠ a n ∧ dist z (a n) < ε n ∧ dist (slope (f n) (a n) z) (d n) < ε n := by
    intro n
    have hne : ∀ᶠ z in 𝓝[≠] (a n), z ≠ a n := self_mem_nhdsWithin
    have hz : ∀ᶠ z in 𝓝[≠] (a n), dist z (a n) < ε n :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ (he n))
    have hs : ∀ᶠ z in 𝓝[≠] (a n), dist (slope (f n) (a n) z) (d n) < ε n :=
      (hd n).tendsto_slope (Metric.ball_mem_nhds _ (he n))
    exact ((happrox n).and (hne.and (hz.and hs))).exists
  choose z hm hne hz hs using hex
  have hzlim : Tendsto z atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_dist ha (squeeze_zero (fun _ => dist_nonneg) ?_ he₀)
    intro n
    rw [dist_comm]
    exact (hz n).le
  have hslim : Tendsto (fun n => slope (f n) (a n) (z n)) atTop (𝓝 c) := by
    simp only [slope_def_field]
    exact hu.tendsto_secants (u := fun n => f n (a n)) (v := fun n => f n (z n))
      hm (fun n => (hne n).symm) hβ ha hzlim hx
  exact tendsto_of_tendsto_of_dist hslim
    (squeeze_zero (fun _ => dist_nonneg) (fun n => (hs n).le) he₀)


end CriticalAMO
