module

public import AA_CauchyPotential
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-! # Compactness on one closed disk, without Hölder space assumptions -/

@[expose] public section
noncomputable section
namespace CriticalAMO.CauchyCut
open MeasureTheory Metric Filter Topology Set
open scoped BoundedContinuousFunction

variable {D : Set ℂ} {M : ℝ} {f : ℂ → ℂ}

structure Data (D : Set ℂ) (M : ℝ) (f : ℂ → ℂ) : Prop where
  cont : Continuous f
  vanish : ∀ z ∉ D, f z = 0
  bound : ∀ z, ‖f z‖ ≤ M

theorem Data.compact (h : Data D M f) (hd : IsCompact D) : HasCompactSupport f :=
  HasCompactSupport.intro hd h.vanish

theorem Data.integral (h : Data D M f) (r : ℝ) (x : ℂ) :
    pot f r x = ∫ t in D, f t * scale r (x-t) :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun t ht => by simp [h.vanish _ ht])).symm

theorem Data.err (h : Data D M f) (hd : IsCompact D) (n : ℕ) (x : ℂ) :
    dist (pot f (rad n) x) (potential f x) ≤
      M * (∫ z, diff 1 z) * rad n / (1 - 1/2) :=
  pot_error h.cont (h.compact hd) h.bound n x

theorem bounded_family (hd : IsCompact D) (hM : 0 ≤ M) :
    ∃ C : ℝ, ∀ f, Data D M f → ∀ x ∈ D, ‖potential f x‖ ≤ C := by
  let U := (fun p : ℂ × ℂ => p.1 - p.2) '' (D ×ˢ D)
  have hu : IsCompact U := (hd.prod hd).image (continuous_fst.sub continuous_snd)
  obtain ⟨C,hC⟩ := hu.exists_bound_of_continuousOn (continuous_scale (rad 0)).continuousOn
  refine ⟨M * C * volume.real D + (M * (∫ z, diff 1 z) * rad 0 / (1 - 1/2)),?_⟩
  intro f h x hx
  have he := h.err hd 0 x
  rw [dist_comm] at he
  have hn := dist_triangle (0:ℂ) (pot f (rad 0) x) (potential f x)
  rw [dist_zero_left,dist_zero_left,dist_comm (pot _ _ _)] at hn
  refine hn.trans (add_le_add ?_ he)
  rw [h.integral]
  refine norm_setIntegral_le_of_norm_le_const hd.measure_lt_top (fun t ht => ?_)
  rw [norm_mul]
  exact mul_le_mul (h.bound _) (hC _ ⟨(x,t),⟨hx,ht⟩,rfl⟩) (norm_nonneg _) hM

theorem pot_oscillation (hd : IsCompact D) (hM : 0 ≤ M) (r : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, dist x y < δ → ∀ f, Data D M f →
      dist (pot f r x) (pot f r y) < ε := by
  let U := (fun p : ℂ × ℂ => p.1 - p.2) '' (D ×ˢ D)
  have hu : IsCompact U := (hd.prod hd).image (continuous_fst.sub continuous_snd)
  have hm : 0 ≤ volume.real D := measureReal_nonneg
  let η := ε / (1 + M * volume.real D)
  have hη : 0 < η := by unfold η; positivity
  have hη' : M * η * volume.real D < ε := by
    have he : η * (1 + M * volume.real D) = ε := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous (continuous_scale r).continuousOn) _ hη
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy f hf
  rw [dist_eq_norm,hf.integral,hf.integral,← integral_sub
    (pot_integrable hf.cont (hf.compact hd) r x).integrableOn
    (pot_integrable hf.cont (hf.compact hd) r y).integrableOn]
  apply lt_of_le_of_lt _ hη'
  refine norm_setIntegral_le_of_norm_le_const hd.measure_lt_top (fun t ht => ?_)
  rw [← mul_sub,norm_mul,← dist_eq_norm]
  have hx' : x-t ∈ U := ⟨(x,t),⟨hx,ht⟩,rfl⟩
  have hy' : y-t ∈ U := ⟨(y,t),⟨hy,ht⟩,rfl⟩
  exact mul_le_mul (hf.bound t) (h _ hx' _ hy' (by simpa using hxy)).le dist_nonneg hM

theorem equicontinuous_family (hd : IsCompact D) (hM : 0 ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ D, ∀ y ∈ D, dist x y < δ → ∀ f, Data D M f →
      dist (potential f x) (potential f y) < ε := by
  have hh : Tendsto (fun n => M * (∫ z, diff 1 z) * rad n / (1 - 1/2)) atTop (𝓝 0) := by
    simpa using (rad_tendsto.const_mul (M * ∫ z, diff 1 z)).div_const (1 - 1/2)
  have ht : 0 < ε / 3 := by positivity
  obtain ⟨n,hn⟩ := (hh.eventually_lt_const ht).exists
  obtain ⟨δ,hδ,h⟩ := pot_oscillation hd hM (rad n) ht
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy f hf
  have hx' := (hf.err hd n x).trans_lt hn
  rw [dist_comm] at hx'
  exact (dist_triangle4 _ (pot f (rad n) x) (pot f (rad n) y) _).trans_lt
    (by linarith [h x hx y hy hxy f hf,(hf.err hd n y).trans_lt hn])

variable {X : Type*} [NormedAddCommGroup X] [CompactSpace D]

/-- All components may have different inputs, provided they have common
support and a single sup norm bound for the unit ball. -/
theorem compact_vector_potential (T : X → D →ᵇ (Fin 2 → ℂ)) (hd : IsCompact D)
    (hM : 0 ≤ M)
    (h : ∀ u, ‖u‖ ≤ 1 → ∀ i, ∃ f, Data D M f ∧ ∀ x : D, T u x i = potential f x) :
    IsCompactOperator T := by
  obtain ⟨C,hC⟩ := bounded_family hd hM
  rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
  refine ⟨closedBall 0 1,closedBall_mem_nhds _ zero_lt_one,?_⟩
  apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 (max 0 C))
  · rintro _ x ⟨u,hu,rfl⟩
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_left _ _)]
    intro i
    obtain ⟨f,hf,he⟩ := h u (by simpa using hu) i
    rw [he]
    exact (hC f hf _ x.2).trans (le_max_right _ _)
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,he⟩ := equicontinuous_family hd hM hε
  refine ⟨δ,hδ,?_⟩
  rintro x y hxy ⟨_,u,hu,rfl⟩
  change dist (T u x) (T u y) < ε
  rw [dist_pi_lt_iff hε]
  intro i
  obtain ⟨f,hf,hf'⟩ := h u (by simpa using hu) i
  rw [hf',hf']
  exact he _ x.2 _ y.2 hxy f hf

end CriticalAMO.CauchyCut
