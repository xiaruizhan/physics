module

public import AA_OrbitUnique
public import AA_PassageGrowth
public import AA_NearGrid

/-! # Escape on the actual graph, with arbitrary chart choices -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real LabelLattice PlaneWind Monodromy
open Monodromy.Exterior (coord)
open scoped Topology

variable {h : ℝ} {p q : Point} {F : P → P}

theorem small_output (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (a : ChartGraph h (coord p) (.inl (coord q))) :
    ∃ b, hit h p b ∧ |b.k| ≤ 1 := by
  rcases le_or_gt |q.k| 1 with hk|hk
  · exact ⟨q,.inl a,hk⟩
  have hn : (coord q).1 ≠ 0 := by
    have ht := norm_ne_zero_iff.mp (q.phase_unit.trans_ne one_ne_zero)
    simp [coord,ht,abs_pos.mp (zero_lt_one.trans hk)]
  have hb := a.sign hh hd
  rw [reciprocalPoint,ite_eq_right hn,← coord_J] at hb
  obtain ⟨_,b,-,he,-⟩ := graph_step hb
  simp only [outputPoint] at he
  rw [← he,coord_J] at hb
  refine ⟨b,.inr hb,?_⟩
  have hr := a.reciprocal hb hh hd
  have hu : |q.k| * |b.k| = 1 := by
    simpa [coord,norm_mul,q.phase_unit,b.phase_unit,SmoothCylinder.half,Complex.norm_exp]
      using congrArg norm hr
  exact (le_mul_of_one_le_left (abs_nonneg _) hk.le).trans_eq hu

theorem hit_small (hh : 0 < h) (hd : Gauss.SmallDivisor h) (p : Point) :
    ∃ b, hit h p b ∧ |b.k| ≤ 1 := by
  obtain ⟨q,a|a⟩ := hit_exists h hh hd p
  · exact small_output hh hd a
  rw [← coord_J] at a
  obtain ⟨b,hb,hk⟩ := small_output hh hd a
  exact ⟨b,by simpa [hit,coord_J,or_comm] using hb,hk⟩

theorem Decodes.escape (hf : Decodes h (Gauss.step h) F) (hh : 0 < h)
    (hs : h < 1) (hd : Gauss.SmallDivisor h) {ε : ℝ} (he : 0 < ε) :
    ∃ T : ℝ, ∀ x ∈ cell, T < physical h x → ∃ j, dist (F x) (embed j) < ε := by
  obtain ⟨R,hR⟩ := near_grid he
  refine ⟨2*R+20,fun x hx ht => ?_⟩
  let p := point h x hx
  obtain ⟨b,hb,hk⟩ := hit_small hh hd p
  obtain ⟨v,w,hv,hg,hw⟩ := hf x hx
  have ho : ChartOrbit h p v := orbit_iff.mpr (by rw [show pos h p = x from pos_point hx]; exact hv)
  apply ((orbit_forward (orbit_unique hh hd ho hb (.inl hg))).trans hw).near
  apply hR _ b hk
  have hp : |p.k| ≤ 1 := coupling_upper hx.2.1
  have hn : |p.e| ≤ 2*|b.e|+20 := by
    rcases hb with ha|ha
    · exact Stability.graph_growth ha hh hs hp hk
    rw [← coord_J] at ha
    simpa only [J,abs_neg] using Stability.graph_growth ha hh hs hp hk
  change 2*R+20 < p.e at ht
  linarith [le_abs_self p.e]

end CriticalAMO.Winding.Decode
