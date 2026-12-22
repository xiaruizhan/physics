module

public import AA_W4Side
public import AA_W4Cone
public import AA_W4Glue

/-! # Filling both ends, then lifting the actual signed cocycle label (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real Filter LabelLattice RealWinding
open Monodromy (Point)
open scoped Topology

abbrev panel : Set P := Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)

variable {p : P}

theorem missing (hp : p ∈ panel) (hn : p ∉ cell) :
    p.2 = 0 ∧ (p.1 = 0 ∨ p.1 = 1) := by
  have hy : |p.2| ≤ 1/2 := abs_le.mpr hp.2
  have h' : ¬ (p.2 = 0 → p.1 ∈ Ioo (0:ℝ) 1) := fun h => hn ⟨hp.1,hy,h⟩
  refine ⟨by by_contra ha; exact h' fun he => (ha he).elim,?_⟩
  rcases hp.1.1.eq_or_lt with hx|hx
  · exact .inl hx.symm
  rcases hp.1.2.eq_or_lt with hx'|hx'
  · exact .inr hx'
  exact (h' fun _ => ⟨hx,hx'⟩).elim

theorem fill_left (hp : p ∈ panel) (hy : |p.2| ≤ 1/4)
    (ha : arctan 8 < angle p) (h : ℝ) : cellLabel h p = 0 := by
  by_cases hc : p ∈ cell
  · have he : 8 < energy p := by
      simpa only [energy,tan_arctan] using strictMonoOn_tan (arctan_mem_Ioo 8) (angle_range hc) ha
    rw [cellLabel_eq h hc]
    apply Chart.large_label (coupling_upper hc.2.1)
    change 8 < physical h p
    rw [physical_center hy]
    exact he
  rw [cellLabel,dite_eq_right hc]
  obtain ⟨h0,hx|hx⟩ := missing hp hc
  · exact hx
  norm_num [angle,h0,hx,cap] at ha
  linarith [neg_pi_div_two_lt_arctan 8]

theorem fill_right (hp : p ∈ panel) (hy : |p.2| ≤ 1/4)
    (ha : angle p < arctan (-8)) (h : ℝ) : cellLabel h p = 1 := by
  by_cases hc : p ∈ cell
  · have he : energy p < -8 := by
      simpa only [energy,tan_arctan] using strictMonoOn_tan (angle_range hc) (arctan_mem_Ioo (-8)) ha
    have he' : (point h p hc).e < -8 := by
      change physical h p < -8
      rw [physical_center hy]
      exact he
    rw [cellLabel_eq h hc,Chart.opp_label (by linarith : (point h p hc).e < 0),
      Chart.large_label _ _ h,zero_add]
    · exact coupling_upper hc.2.1
    change 8 < -(point h p hc).e
    linarith
  rw [cellLabel,dite_eq_right hc]
  obtain ⟨h0,hx|hx⟩ := missing hp hc
  · norm_num [angle,h0,hx,cap] at ha
    linarith [neg_pi_div_two_lt_arctan 8]
  exact hx

theorem cellLabel_cont : ContinuousOn (fun z : ℝ × P => cellLabel z.1 z.2)
    (Ico (0:ℝ) 1 ×ˢ panel) := by
  intro z hz
  by_cases hp : z.2 ∈ cell
  · apply (cellLabel_interior z ⟨hz.1,hp⟩).mono_of_mem_nhdsWithin
    by_cases hy : z.2.2 = 0
    · have ht : ∀ᶠ w in 𝓝 z, w.2.1 ∈ Ioo (0:ℝ) 1 :=
        (continuous_snd.fst.tendsto z).eventually (isOpen_Ioo.mem_nhds (hp.2.2 hy))
      filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with w hw hx
      exact ⟨hw.1,hw.2.1,abs_le.mpr hw.2.2,fun _ => hx⟩
    have ht := continuous_snd.snd.continuousAt.eventually_ne hy
    filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with w hw hv
    exact ⟨hw.1,hw.2.1,abs_le.mpr hw.2.2,fun e => (hv e).elim⟩
  obtain ⟨hy,hx⟩ := missing hz.2 hp
  have ht : ∀ᶠ w in 𝓝 z, |w.2.2| < 1/4 :=
    (continuous_snd.snd.abs.tendsto z).eventually_lt_const (by rw [hy]; norm_num)
  have ha := (continuous_angle.comp continuous_snd).tendsto z
  rcases hx with hx|hx
  · have hb : arctan 8 < angle z.2 := by simpa [angle,hy,hx,cap] using arctan_lt_pi_div_two 8
    refine (continuousWithinAt_const (b:=(0:ℝ))).congr_of_eventuallyEq_of_mem ?_ hz
    filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds,
      (ha.eventually_const_lt hb).filter_mono nhdsWithin_le_nhds] with w hw h₁ h₂
    exact fill_left hw.2 h₁.le h₂ _
  have hb : angle z.2 < arctan (-8) := by
    norm_num [angle,hy,hx,cap]
    linarith [arctan_lt_pi_div_two 8]
  refine (continuousWithinAt_const (b:=(1:ℝ))).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds,
    (ha.eventually_lt_const hb).filter_mono nhdsWithin_le_nhds] with w hw h₁ h₂
  exact fill_right hw.2 h₁.le h₂ _

theorem actual_label :
    ∃ L : ℝ → P → ℝ, ContinuousOn (fun z : ℝ × P => L z.1 z.2) (Ico (0:ℝ) 1 ×ˢ univ) ∧
      ∀ h ∈ Ico (0:ℝ) 1, Shift (L h) h ∧ L h 0 = 0 ∧
        (∀ p ∈ panel, L h p = cellLabel h p) ∧
        (∀ p : P, |L h p - p.1 - h*p.2| ≤ 4) :=
  glue_label cellLabel_cont cellLabel_side cellLabel_seam cellLabel_bound cellLabel_zero

end CriticalAMO.Winding
