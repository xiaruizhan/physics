module

public import AA_GraphEscape
public import AA_PassageSection

/-! # Continuity at the whole grid for the actual monodromy correspondence -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set Filter Real LabelLattice PlaneWind Monodromy
open Winding Winding.Decode
open scoped Topology

theorem PlaneWind.translateEq.orbit {x y : P} (a : translateEq x y) : equiv x y := by
  obtain ⟨j,hj⟩ := a
  exact ⟨j,.inl hj⟩

namespace Stability

variable {h : ℝ} {F : P → P}

theorem at_input (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j)))
    {x : P} (hx : x ∉ range embed) :
    ∃ p q, translateEq (pos h p) x ∧ Passage h p q ∧
      translateEq (pos (Gauss.step h) q) (F x) := by
  obtain ⟨p,q,hp,hq⟩ := passage_off_grid hh hd hx
  refine ⟨p,q,hp,hq,(ha p q hq).trans ?_⟩
  obtain ⟨i,rfl⟩ := hp
  exact hl _ i

theorem decodes (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j))) :
    Decodes h (Gauss.step h) F := by
  intro x hx
  have hn : x ∉ range embed := by rintro ⟨j,rfl⟩; exact not_lattice hx j rfl
  obtain ⟨p,q,hp,hq,hf⟩ := at_input hh hd ha hl hn
  exact ⟨p,q,hp.orbit.symm,hq.graph hh hd,hf.orbit⟩

private theorem right_energy (h T : ℝ) : ∀ᶠ x : P in 𝓝 0, 0 ≤ x.1 → x ≠ 0 →
    x ∈ cell ∧ T < physical h x := by
  have ha : arctan T < angle 0 := by simpa [angle,cap] using arctan_lt_pi_div_two T
  filter_upwards [(continuous_angle.tendsto 0).eventually_const_lt ha,
    (continuous_fst.tendsto (0:P)).eventually_lt_const (by norm_num : (0:P).1 < 1),
    (continuous_snd.abs.tendsto (0:P)).eventually_lt_const (by norm_num : |(0:P).2| < 1/4)]
    with x ang hx hy hx₀ hn
  have hc : x ∈ cell := ⟨⟨hx₀,hx.le⟩,by linarith,
    fun hz => ⟨hx₀.lt_of_ne fun he => hn (Prod.ext he.symm hz),hx⟩⟩
  refine ⟨hc,?_⟩
  rw [physical_center hy.le]
  simpa only [energy,tan_arctan] using strictMonoOn_tan (arctan_mem_Ioo T) (angle_range hc) ang

private theorem near_origin (hf : Decodes h (Gauss.step h) F) (hh : 0 < h)
    (hs : h < 1) (hd : Gauss.SmallDivisor h) (hz : F 0 = 0)
    (ho : ∀ x, translateEq (-(F x)) (F (-x))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : P in 𝓝 0, ∃ j, dist (F x) (embed j) < ε := by
  obtain ⟨T,hT⟩ := hf.escape hh hs hd he
  have hn : Tendsto (fun x : P => -x) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:P)
  filter_upwards [right_energy h T,hn.eventually (right_energy h T)] with x hx hy
  by_cases h0 : x = 0
  · exact ⟨0,by simpa [h0,hz,embed]⟩
  rcases le_total 0 x.1 with hp|hp
  · exact hT _ (hx hp h0).1 (hx hp h0).2
  obtain ⟨hc,ht⟩ := hy (neg_nonneg.mpr hp) (neg_ne_zero.mpr h0)
  obtain ⟨j,hj⟩ := ho x
  exact (show equiv (F (-x)) (F x) from equiv.symm ⟨j,.inr hj⟩).near (hT _ hc ht)

theorem grid_continuous (hh : 0 < h) (hs : h < 1) (hd : Gauss.SmallDivisor h)
    (hz : F 0 = 0) (ho : ∀ x, translateEq (-(F x)) (F (-x)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j)))
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p))) :
    Continuous (fun y => wrap (F y + F y)) := by
  let g := fun x : P => wrap (x+x)
  have hc : Continuous g := wrap_cont.comp (continuous_id.add continuous_id)
  have h₀ : ContinuousAt (g ∘ F) 0 := by
    rw [ContinuousAt, Function.comp_apply,hz]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hg⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε hε
    filter_upwards [near_origin (decodes hh hd ha hl) hh hs hd hz ho hδ] with x hx
    obtain ⟨j,hj⟩ := hx
    have he : g (F x - embed j) = g (F x) :=
      grid_iff.mp ⟨j,(sub_add_cancel _ _).symm⟩
    rw [Function.comp_apply,← he]
    apply hg
    rwa [dist_zero_right,← dist_eq_norm]
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hn : x ∈ range embed
  case neg => exact (local_off_grid hh hd ha hl hn).1
  obtain ⟨j,rfl⟩ := hn
  have ht : ContinuousAt (fun y => y - embed j) (embed j) :=
    continuousAt_id.sub continuousAt_const
  have hb : ContinuousAt (g ∘ F) (embed j - embed j) := by rwa [sub_self]
  refine (hb.comp (f := fun y => y - embed j) ht).congr (Eventually.of_forall fun y => ?_)
  simpa only [Function.comp_apply,sub_add_cancel] using grid_iff.mp (hl (y - embed j) j)

end Stability
end CriticalAMO
