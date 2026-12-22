module

public import AA_WindingLocal
public import AA_OrdinaryLocal
public import AA_PassageFlip
public import AA_HarperMidline
import Mathlib.Tactic.Linarith

/-! # I9 on the full frequency interval from the actual signed ordinary branch -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Decode
open Monodromy (Point harper)
open scoped Topology Stability

variable {h : ℝ} {F : P → P} {N : ℤ}

private def positiveInput (E : ℝ) := Decode.flip (harper E)

private theorem positive_pos (h E : ℝ) : pos h (positiveInput E) = (parameter E,0) := by
  have hp : positiveInput E = point h (parameter E,0) (source_cell E) := by
    apply Stability.params_injective
    rw [source_params]
    simp [positiveInput,Decode.flip,harper,Orientation.params]
  rw [hp,pos_point]

private theorem positive_ordinary (hh : 0 < h) (hs : h < 1) (hd : Gauss.SmallDivisor h)
    (E : ℝ) (hE : E ∈ Ici (0:ℝ)) : ∃ q, Stability.Passage h (positiveInput E) q := by
  obtain ⟨c⟩ := Monodromy.construct (harper E).phase_unit (harper E).surface hh hd
  have hm := AntiDecay.all_framed c hh hs (by change -2 ≤ E; linarith [show 0 ≤ E from hE])
    (by simp [harper])
  obtain ⟨W,hw⟩ := SmoothCylinder.Frame.ordinary_exists
    (F := c.D.F) (r := c.D.δ/2) (R := 2*c.D.δ⁻¹) hm
  obtain ⟨q,hq⟩ := Stability.passage_of_ordinary (p := harper E) hw hh
  exact ⟨Decode.flip q,hq.flip hh hd⟩

theorem harper_half_branch (hh : 0 < h) (hs : h < 1) (hd : Gauss.SmallDivisor h) :
    ∃ q : ℝ → Point, ContinuousOn q (Ici 0) ∧
      ∀ E ∈ Ici 0, Stability.Passage h (Decode.flip (harper E)) (q E) := by
  classical
  let : Nonempty Point := ⟨harper 0⟩
  choose! q hq using positive_ordinary hh hs hd
  refine ⟨q,?_,hq⟩
  have hp : Continuous positiveInput := by
    apply Stability.isom.comp_continuous_iff.mp
    change Continuous (fun E : ℝ => (E,-(-1:ℂ),-(0:ℝ)))
    fun_prop
  intro E hE
  obtain ⟨f,_,⟨_,S,hS,hf⟩,ht⟩ := (hq E hE).neighborhood hh hd
  refine ((hf.continuousOn.continuousAt hS).comp (f := positiveInput)
    hp.continuousAt).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hE
  filter_upwards [self_mem_nhdsWithin,
    ((hp.tendsto E).eventually ht).filter_mono nhdsWithin_le_nhds] with x hx hx'
  exact (hq x hx).unique hx' hh hd

private theorem vary_height (hh : 0 < h) (hs : h < 1) (hd : Gauss.SmallDivisor h)
    (hc : Continuous F)
    (hg : ∀ p q, Stability.Passage h p q → ∃ j : Z, F (pos h p) = pos (Gauss.step h) q + embed j)
    {E : ℝ} (hE : 0 ≤ E) :
    |(F (parameter E,0)).2 - (F (1/2,0)).2| ≤ 2 := by
  obtain ⟨q,hq,ha⟩ := harper_half_branch hh hs hd
  let Y := fun e : ℝ => (F (parameter e,0)).2
  let f := fun e : ℝ => Y e - height (q e).k
  have hf : ContinuousOn f (Ici 0) := by
    have hy : Continuous Y := by unfold Y parameter; fun_prop
    have hk : ContinuousOn (fun e => (q e).k) (Ici 0) :=
      (Stability.isom.comp_continuousOn_iff.mpr hq).snd.snd
    exact hy.continuousOn.sub (height_cont.comp_continuousOn hk)
  have hm : f '' Ici 0 ⊆ range (fun j : ℤ => (j:ℝ)) := by
    rintro _ ⟨e,he,rfl⟩
    obtain ⟨j,hj⟩ := hg _ _ (ha e he)
    rw [show pos h (Decode.flip (harper e)) = _ from positive_pos h e] at hj
    have hu : Y e = height (q e).k + (j.2:ℝ) := congrArg Prod.snd hj
    exact ⟨j.2,by simp [f,hu]⟩
  have ht : f E = f 0 := (countable_range (fun j : ℤ => (j:ℝ))).isTotallyDisconnected _ hm
    (isPreconnected_Ici.image f hf) (mem_image_of_mem f hE) (mem_image_of_mem f le_rfl)
  have hz : Y 0 = (F (1/2,0)).2 := by simp [Y,parameter]
  change |Y E - (F (1/2,0)).2| ≤ 2
  unfold f at ht
  rw [← hz]
  obtain ⟨a,b⟩ := height_mem (q E).k
  obtain ⟨c,d⟩ := height_mem (q 0).k
  exact abs_le.mpr (by constructor <;> linarith)

theorem i9 (hh : 0 < h) (hs : h < 1) (hd : Gauss.SmallDivisor h)
    (hc : Continuous F) (hz : F 0 = 0) (ho : ∀ p, F (-p) = -F p)
    (hl : ∀ p j, F (p + embed j) = F p + embed (step N j))
    (hg : ∀ p q, Stability.Passage h p q → ∃ j : Z, F (pos h p) = pos (Gauss.step h) q + embed j)
    (x : ℝ) : |(F (x,0)).2 - x| ≤ 4 := by
  have hr (t : ℝ) : (F (-t,0)).2 = -(F (t,0)).2 := by
    simpa using congrArg Prod.snd (ho (t,0))
  have ht (t : ℝ) (m : ℤ) : (F (t+m,0)).2 = (F (t,0)).2 + (m:ℝ) := by
    simpa [embed,step,Prod.mk_add_mk] using congrArg Prod.snd (hl (t,0) (m,0))
  have hhalf : (F (1/2,0)).2 = 1/2 := by
    have he := ht (-(1/2)) 1
    rw [hr,Int.cast_one,show -(1/2:ℝ)+1 = 1/2 by norm_num] at he
    linarith
  have hu (t : ℝ) (ha : 0 ≤ t) (hb : t ≤ 1/2) : |(F (t,0)).2 - t| ≤ 4 := by
    rcases ha.eq_or_lt with rfl|ha
    · change |(F 0).2 - 0| ≤ 4
      rw [hz]
      norm_num
    have he := parameter_source (show t ∈ Ioo (0:ℝ) 1 from ⟨ha,by linarith⟩)
    have hv : 0 ≤ sourceEnergy t := by
      apply Real.arctan_nonneg.mp
      have hm : 0 ≤ Real.arctan (sourceEnergy t) / Real.pi := by
        unfold parameter at he
        linarith
      simpa using (le_div_iff₀ Real.pi_pos).mp hm
    have hc' := vary_height hh hs hd hc hg hv
    rw [he,hhalf] at hc'
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hc'])
  let m := ⌊x+1/2⌋
  have hm : |x-m| ≤ 1/2 := abs_le.mpr (by
    unfold m
    constructor <;> linarith [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)])
  have he := ht (x-m) m
  rw [sub_add_cancel] at he
  rw [he,add_sub_assoc,← neg_sub x (m:ℝ),← sub_eq_add_neg]
  rcases le_total 0 (x-m) with hp|hn
  · exact hu _ hp (abs_le.mp hm).2
  have hv := hu (-(x-m)) (neg_nonneg.mpr hn) (neg_le.mpr (abs_le.mp hm).1)
  rw [hr,neg_sub_neg,abs_sub_comm] at hv
  exact hv

end CriticalAMO.Winding
