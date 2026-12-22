module

public import AA_Floquet
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

/-! # Passing one finite cyclic Green column to the infinite lattice -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper
open Filter Topology
open scoped ENNReal

theorem eventually_no_alias {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (i j : ℤ) :
    ∀ᶠ n in atTop, ((i : ZMod (q n)) = j ↔ i = j) := by
  filter_upwards [hq.eventually (eventually_gt_atTop (j-i).natAbs)] with n hn
  refine ⟨fun h => ?_, fun h => congrArg _ h⟩
  by_contra hne
  have hd := ((ZMod.intCast_eq_intCast_iff i j _).mp h).dvd
  have := Int.natAbs_le_of_dvd_ne_zero hd (by omega)
  omega

theorem eventually_no_alias_on {q : ℕ → ℕ} (hq : Tendsto q atTop atTop) (s : Finset ℤ) :
    ∀ᶠ n in atTop, Set.InjOn (fun i : ℤ => (i : ZMod (q n))) (s : Set ℤ) := by
  change ∀ᶠ n in atTop, ∀ ⦃i : ℤ⦄, i ∈ s → ∀ ⦃j : ℤ⦄, j ∈ s →
    (i : ZMod (q n)) = j → i = j
  exact s.eventually_all.mpr fun i _ => s.eventually_all.mpr fun j _ =>
    (eventually_no_alias hq i j).mono fun _ he => he.mp

abbrev Cyclic (q : ℕ) := EuclideanSpace ℂ (ZMod q)

def liftCyclic {q : ℕ} (v : Cyclic q) : ℤ → ℂ := fun i => v (i : ZMod q)

theorem cyclic_norm {q : ℕ} [NeZero q] (v : Cyclic q) {s : Finset ℤ}
    (hi : Set.InjOn (fun i : ℤ => (i : ZMod q)) (s : Set ℤ)) :
    ∑ i ∈ s, ‖liftCyclic v i‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold liftCyclic
  rw [← Finset.sum_image (f := fun i => ‖v i‖^2) hi]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)

/-- A bounded sequence of cyclic columns has a subsequence converging on
each fixed site to a square-summable vector, despite periodic extension. -/
theorem column_subseq {q : ℕ → ℕ} [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    {K : ℝ} (v : ∀ n, Cyclic (q n)) (hb : ∀ n, ‖v n‖ ≤ K) :
    ∃ (w : Space) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ i, Tendsto (fun n => liftCyclic (v (φ n)) i) atTop (𝓝 (w i)) := by
  have hc := isCompact_pi_infinite (s := fun _ : ℤ => Metric.closedBall (0 : ℂ) K)
    (fun _ => isCompact_closedBall _ _)
  have hv (n : ℕ) : liftCyclic (v n) ∈ {x | ∀ i : ℤ, x i ∈ Metric.closedBall (0 : ℂ) K} := by
    intro i
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (PiLp.norm_apply_le (v n) (i : ZMod (q n))).trans (hb n)
  obtain ⟨w,_,φ,hφ,ht⟩ := hc.tendsto_subseq hv
  have hw (i : ℤ) : Tendsto (fun n => liftCyclic (v (φ n)) i) atTop (𝓝 (w i)) :=
    tendsto_pi_nhds.mp ht i
  have hl : Memℓp w 2 := by
    apply memℓp_gen' (C := K^2)
    intro s
    have he : ∀ᶠ n in atTop, ∑ i ∈ s, ‖liftCyclic (v (φ n)) i‖ ^ 2 ≤ K^2 := by
      filter_upwards [eventually_no_alias_on (hq.comp hφ.tendsto_atTop) s] with n hn
      exact (cyclic_norm (v (φ n)) hn).trans (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
    have hlim : Tendsto (fun n => ∑ i ∈ s, ‖liftCyclic (v (φ n)) i‖ ^ 2)
        atTop (𝓝 (∑ i ∈ s, ‖w i‖ ^ 2)) :=
      tendsto_finsetSum s (fun i _ => (hw i).norm.pow 2)
    simpa using le_of_tendsto hlim he
  exact ⟨⟨w,hl⟩,φ,hφ,hw⟩

def CyclicGreen {q : ℕ} (r θ E : ℝ) (ζ : ℂ) (v : Cyclic q) : Prop :=
  ∀ i : ℤ, (E : ℂ) * v (i : ZMod q) -
    (ζ * v ((i : ZMod q)+1) + ζ⁻¹ * v ((i : ZMod q)-1) + V r θ i * v (i : ZMod q)) =
      if (i : ZMod q) = 0 then 1 else 0

def twistedResidual (r θ E : ℝ) (ζ : ℂ) (w : ℤ → ℂ) (i : ℤ) : ℂ :=
  (E : ℂ) * w i - (ζ * w (i+1) + ζ⁻¹ * w (i-1) + V r θ i * w i)

theorem CyclicGreen.site {q : ℕ} {v : Cyclic q} {r θ E : ℝ} {ζ : ℂ}
    (h : CyclicGreen r θ E ζ v) (i : ℤ) (hi : (i : ZMod q) = 0 ↔ i = 0) :
    twistedResidual r θ E ζ (liftCyclic v) i = if i = 0 then 1 else 0 := by
  unfold twistedResidual liftCyclic
  rw [Int.cast_add,Int.cast_one,Int.cast_sub,Int.cast_one,h]
  simp only [hi]

theorem column_eq {α θ E : ℝ} {w : Space} (i : ℤ)
    (h : twistedResidual α θ E 1 w i = if i = 0 then 1 else 0) :
    (E • w - phaseH α θ w : Space) i = (lp.single 2 (0 : ℤ) (1 : ℂ) : Space) i := by
  change (E : ℂ) * w i - phaseH α θ w i = _
  rw [phaseH_apply]
  simp only [twistedResidual, one_mul, inv_one,V] at h
  rw [h]
  by_cases hi : i = 0
  · simp [hi]
  · rw [lp.single_apply_ne _ _ _ hi]
    simp [hi]

theorem residual_limit {r p : ℕ → ℝ} {z : ℕ → ℂ} {v : ℕ → ℤ → ℂ}
    {α θ E : ℝ} {w : ℤ → ℂ} (hr : Tendsto r atTop (𝓝 α))
    (hp : Tendsto p atTop (𝓝 θ)) (hz : Tendsto z atTop (𝓝 1))
    (hw : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (w i))) (i : ℤ) :
    Tendsto (fun n => twistedResidual (r n) (p n) E (z n) (v n) i) atTop
      (𝓝 (twistedResidual α θ E 1 w i)) := by
  have hcont : Continuous (fun x : ℝ × ℝ => V x.1 x.2 i) := by unfold V; fun_prop
  have hV := (hcont.tendsto (α,θ)).comp (hr.prodMk_nhds hp)
  unfold twistedResidual
  exact ((hw i).const_mul (E : ℂ)).sub
    (((hz.mul (hw (i+1))).add ((hz.inv₀ one_ne_zero).mul (hw (i-1)))).add (hV.mul (hw i)))

theorem limit_green {q : ℕ → ℕ} [∀ n, NeZero (q n)] (hq : Tendsto q atTop atTop)
    {r p : ℕ → ℝ} {z : ℕ → ℂ} {α θ E K : ℝ} (hr : Tendsto r atTop (𝓝 α))
    (hp : Tendsto p atTop (𝓝 θ)) (hz : Tendsto z atTop (𝓝 1))
    (v : ∀ n, Cyclic (q n)) (hb : ∀ n, ‖v n‖ ≤ K)
    (hg : ∀ n, CyclicGreen (r n) (p n) E (z n) (v n)) :
    ∃ w : Space, E • w - phaseH α θ w = lp.single 2 (0 : ℤ) (1 : ℂ) := by
  obtain ⟨w,φ,hφ,hw⟩ := column_subseq hq v hb
  have ht := hφ.tendsto_atTop
  refine ⟨w,lp.ext ?_⟩
  funext i
  apply column_eq
  have he := residual_limit (E := E) (w := fun i => w i)
    (v := fun n => liftCyclic (v (φ n))) (hr.comp ht) (hp.comp ht) (hz.comp ht) hw i
  apply tendsto_nhds_unique he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_no_alias (hq.comp ht) i 0] with n hn
  exact ((hg (φ n)).site i (by simpa using hn)).symm

end CriticalAMO.Harper
