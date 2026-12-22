module

public import AA_SampleLimit
public import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Linarith

/-! # Strict interior maximum estimate from one two-point constraint -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Metric SampleLimit
open scoped Topology

variable {K U : Set ℂ} {a b : ℂ}

theorem moving {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {w : ι → ℂ} {c z : ℂ}
    (ho : IsOpen U) (hd : ∀ i, DifferentiableOn ℂ (F i) U)
    (hb : ∀ i, ∀ z ∈ U, ‖F i z‖ ≤ 1) (hc : c ∈ U)
    (hw : Tendsto w l (𝓝 c)) (hz : Tendsto (fun i => F i c) l (𝓝 z)) :
    Tendsto (fun i => F i (w i)) l (𝓝 z) := by
  obtain ⟨L,hL⟩ := modulus ho (K := fun _ => 1) continuousOn_const hd hb hc
  rw [tendsto_iff_dist_tendsto_zero]
  have h := (tendsto_iff_dist_tendsto_zero.mp hw).const_mul L
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _
    (show Tendsto (fun i => L * dist (w i) c + dist (F i c) z) l (𝓝 0) by
      simpa using h.add (tendsto_iff_dist_tendsto_zero.mp hz))
  filter_upwards [hw.eventually hL] with i hi
  exact (dist_triangle _ (F i c) _).trans (add_le_add_left (hi i) _)

theorem strict_max (ho : IsOpen U) (hp : IsPreconnected U) (hk : IsCompact K)
    (hs : K ⊆ U) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ f : ℂ → ℂ, DifferentiableOn ℂ f U →
      (∀ z ∈ U, ‖f z‖ ≤ 1) → ‖f a + f b‖ ≤ 1 → ∀ z ∈ K, ‖f z‖ ≤ κ := by
  by_contra! hn
  have bad (n : ℕ) : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧
      (∀ z ∈ U, ‖f z‖ ≤ 1) ∧ ‖f a + f b‖ ≤ 1 ∧ ∃ z ∈ K, 1-1/((n:ℝ)+1) < ‖f z‖ :=
    hn _ (sub_nonneg.mpr (div_le_self zero_le_one (by simp))) (sub_lt_self _ (by positivity))
  choose F hd hl he w hw hw' using bad
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  obtain ⟨c,hc,hc'⟩ := hk.ultrafilter_le_nhds' (Ultrafilter.map w u)
    (Ultrafilter.mem_map.mpr (Eventually.of_forall hw))
  rw [Ultrafilter.coe_map] at hc'
  have lim (z : ℂ) : ∃ v, z ∈ U → Tendsto (fun i => F i z) l (𝓝 v) := by
    by_cases hz : z ∈ U
    · obtain ⟨v,_,hv⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds'
        (Ultrafilter.map (fun i => F i z) u) (Ultrafilter.mem_map.mpr
          (Eventually.of_forall fun i => mem_closedBall.mpr (by
            rw [dist_zero_right]
            exact hl i z hz)))
      rw [Ultrafilter.coe_map] at hv
      exact ⟨v,fun _ => hv⟩
    exact ⟨0,fun h => (hz h).elim⟩
  choose f hf using lim
  have hx : Tendsto w l (𝓝 c) := hc'
  have hlim := (moving ho hd hl (hs hc) hx (hf c (hs hc))).norm
  have hbound (z) (hz : z ∈ U) : ‖f z‖ ≤ 1 :=
    le_of_tendsto (hf z hz).norm (Eventually.of_forall fun i => hl i z hz)
  have hε := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left
    (Ultrafilter.of_le (atTop : Filter ℕ))
  have hm : ‖f c‖ = 1 := by
    apply (hbound c (hs hc)).antisymm
    simpa using le_of_tendsto_of_tendsto (tendsto_const_nhds (x := (1:ℝ)) |>.sub hε)
      hlim (Eventually.of_forall fun i => (hw' i).le)
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hp ho
    (normal ho (K := fun _ => 1) continuousOn_const hd hl hf) (hs hc)
    (fun z hz => (hbound z hz).trans_eq hm.symm)
  have h := le_of_tendsto ((hf a ha).add (hf b hb)).norm (Eventually.of_forall he)
  rw [hconst ha,hconst hb,Function.const_apply,Function.const_apply,← two_mul,norm_mul,hm] at h
  norm_num at h


theorem two_point (ho : IsOpen U) (hp : IsPreconnected U) (hk : IsCompact K)
    (hs : K ⊆ U) (ha : a ∈ U) (hb : b ∈ U) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ f : ℂ → ℂ, ∀ m : ℝ, 0 < m →
      DifferentiableOn ℂ f U → (∀ z ∈ U, ‖f z‖ ≤ m) →
      ‖f a + f b‖ ≤ m → ∀ z ∈ K, ‖f z‖ ≤ κ*m := by
  obtain ⟨κ,h₁,h₂,hκ⟩ := strict_max ho hp hk hs ha hb
  refine ⟨κ,h₁,h₂,fun f m hm hd hf he z hz => ?_⟩
  have hr (v : ℂ) : ‖v / (m:ℂ)‖ = ‖v‖/m := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hm.le]
  have hb' := hκ (fun w => f w / m) (hd.div_const _) (fun w hw => by
    rw [hr,div_le_iff₀ hm,one_mul]
    exact hf w hw)
    (by rw [← add_div,hr,div_le_iff₀ hm,one_mul]; exact he) z hz
  rwa [hr,div_le_iff₀ hm] at hb'

end CriticalAMO.Stability
