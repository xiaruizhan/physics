module

public import AA_GridContinuity
public import AA_PassageChoice
public import AA_OrientationMatch
public import AA_WindingPassage
public import AA_WindingI9

/-! # From the actual monodromy correspondence to the normalized open map -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice PlaneWind Decode Stability
open scoped Topology

variable {h : ℝ} {L M : P → ℝ}

theorem actual_plane (hh : h ∈ Ioo (0:ℝ) 1) (hd : Gauss.SmallDivisor h) :
    ∃ F : P → P, Continuous F ∧ IsOpenMap F ∧ F 0 = 0 ∧ (∀ x, F (-x) = -F x) ∧
      LocalAway F (range embed) ∧ (∀ x j, translateEq (F x) (F (x+embed j))) ∧
      (∀ p q, Stability.Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p))) := by
  obtain ⟨f,hz,hg,ho,hl,ha⟩ := choice_grid hh.1 hd
  have hi := fun x hx => (local_off_grid hh.1 hd ha hl (x:=x) hx).2
  obtain ⟨F,hc,hu,h₀,hn,he,ht⟩ := lift_grid hz hg ho hl
    (grid_continuous hh.1 hh.2 hd hz ho hl ha) hi
  refine ⟨F,hc,hu,h₀,hn,?_,ht,fun p q a => (ha p q a).trans (he _)⟩
  intro x hx
  obtain ⟨s,hs,hj⟩ := hi x hx
  refine ⟨s,hs,fun y hy z hz hyz => hj hy hz ?_⟩
  exact grid_iff.mp ((he y).trans (by rw [hyz]; exact (he z).symm))

theorem actual_step (hh : h ∈ Ioo (0:ℝ) 1) (hi : Irrational h) (hd : Gauss.SmallDivisor h)
    (hL : PhysicalLabel L h) (hM : PhysicalLabel M (Gauss.step h))
    (hl : Continuous L) (hm : Continuous M) (h₀ : L 0 = 0) (h₁ : M 0 = 0)
    (hb : ∀ p, |L p - (p.1 + h * p.2)| ≤ 4)
    (hb' : ∀ p, |M p - (p.1 + Gauss.step h * p.2)| ≤ 4) :
    ∃ F, Step F L M h (Gauss.step h) (Gauss.digit h) 4 ∧ HeightLift h F ∧
      GraphLift h (Gauss.step h) F ∧ RegularLift h (Gauss.step h) F := by
  obtain ⟨F,hc,hu,hz,ho,hinj,ht,ha⟩ := actual_plane hh hd
  obtain ⟨hs,hi'⟩ := Gauss.step_mem hh hi
  have he : h⁻¹ = (Gauss.digit h : ℝ) + Gauss.step h := by rw [Gauss.step,add_sub_cancel]
  have he' : h⁻¹ = ((Gauss.digit h : ℤ) : ℝ) + Gauss.step h := by simpa using he
  have hg : DeckAway F (range embed) := by
    intro x _ j
    obtain ⟨z,hzp⟩ := ht x j
    exact ⟨z,.inl hzp⟩
  have hx : ∀ x ∉ range embed, OrientedAt h (Gauss.step h) (L x) (M (F x)) := by
    intro x hnx
    obtain ⟨p,q,⟨i,hi⟩,⟨_,_,_,_,_,_,_,_,a⟩,⟨j,hj⟩⟩ := at_input hh.1 hd ha ht hnx
    obtain ⟨A,B,r,V,g,v,hw,hw'⟩ := a.at_pos hL hM
    rw [hj,hi]
    exact ⟨A,B,r,V,g,v,(Match.of_shift hL.1 _ _).trans hw,(Match.of_shift hM.1 _ _).trans hw'⟩
  obtain ⟨hv,hj⟩ := PlaneWind.oriented hc (countable_range embed) hinj hg hL.1 hM.1 hl hm
    hh.1 he' ⟨hs.1.le,hs.2⟩ hi' hx
  have H : Step F L M h (Gauss.step h) (Gauss.digit h) 4 :=
    ⟨by norm_num,⟨hh.1,hh.2.le⟩,⟨hs.1,hs.2.le⟩,Gauss.digit_pos hh,he,hc,hu,hz,hj,hb,hb',
      by simpa [hz,h₁,h₀] using hv,i9 hh.1 hh.2 hd hc hz ho hj ha⟩
  have hf := decodes hh.1 hd ha ht
  exact ⟨F,H,hf.height hh.1 hd,hf.graph,regular_of_passage (passage_cover hh.1 hd)
    (fun _ _ a => a.neighborhood hh.1 hd) (fun _ _ a => (ha _ _ a).orbit.symm)
    (H.preserves ho)⟩

end CriticalAMO.Winding
