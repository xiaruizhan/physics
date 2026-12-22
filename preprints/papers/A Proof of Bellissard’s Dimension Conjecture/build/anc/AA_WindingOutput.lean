module

public import AA_WindingNormalize
public import AA_WindingParity
public import AA_WindingSignLip
import Mathlib.Tactic.Linarith

/-! # Recovering Lipschitz bounds on the actual signed output chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Decode CriticalAMO.Orientation
open Monodromy (Point)
open scoped NNReal Topology Stability

variable {h E₀ : ℝ} {v : ℝ → P}

theorem Represented.shift (H : Represented h v E₀) (j : Z) :
    Represented h (fun E => v E - embed j) E₀ := by
  obtain ⟨p,K,S,hS,hp,hv⟩ := H
  refine ⟨p,K,S,hS,hp,?_⟩
  filter_upwards [hv] with E ht
  exact ht.trans ⟨-j,.inl (by rw [sub_eq_add_neg,
    show embed (-j) = -embed j by ext <;> simp [embed]])⟩

private theorem close_window (hc : Continuous v) (hw : v E₀ ∈ window (1/100)) :
    ∀ᶠ E in 𝓝 E₀, v E ∈ cell ∧ |(v E).2| < 1/4 := by
  obtain ⟨⟨hl,hu⟩,hy⟩ := hw
  have hi : (v E₀).1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  have hz : |(v E₀).2| < 1/4 := by linarith
  filter_upwards [(hc.fst.tendsto E₀).eventually (isOpen_Ioo.mem_nhds hi),
    (hc.snd.abs.tendsto E₀).eventually_lt_const hz] with E hx ht
  exact ⟨⟨⟨hx.1.le,hx.2.le⟩,by linarith,fun _ => hx⟩,ht⟩

private theorem projection_lip {p : ℝ → Point} {K : ℝ≥0} {S : Set ℝ}
    (hp : LipschitzOnWith K p S) :
    LipschitzOnWith K (fun E => (p E).e) S ∧ LipschitzOnWith K (fun E => (p E).k) S := by
  refine ⟨LipschitzOnWith.of_dist_le_mul ?_,LipschitzOnWith.of_dist_le_mul ?_⟩ <;>
    intro x hx y hy <;> have hm := hp.dist_le_mul x hx y hy <;>
    rw [← Stability.isom.dist_eq,params,params,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff] at hm
  · exact hm.1
  exact hm.2.2

theorem Represented.output (H : Represented h v E₀) (hc : Continuous v)
    (hw : v E₀ ∈ window (1/100)) :
    ∃ (K : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 E₀ ∧ LipschitzOnWith K (fun E => energy (v E)) S ∧
      LipschitzOnWith K (fun E => coupling (v E).2) S := by
  obtain ⟨p,K,S,hS,hp,hk,hv⟩ := H.small
  have hu : ContinuousAt (params ∘ p) E₀ :=
    Stability.isom.continuous.continuousAt.comp (hp.continuousOn.continuousAt hS)
  have ht : ContinuousAt (fun E => |height (p E).k|) E₀ :=
    (((show Continuous height by unfold height; fun_prop).continuousAt.comp
      (f := fun E => (p E).k) hu.snd.snd)).abs
  have hl : |height (p E₀).k| < 3/4 := by linarith [height_small hk]
  have hi : ∀ᶠ E in 𝓝 E₀, E ∈ S ∧ v E ∈ cell ∧
      |energy (v E)| = |(p E).e| ∧ |coupling (v E).2| = |(p E).k| := by
    filter_upwards [hS,hv,close_window hc hw,ht.eventually_lt_const hl] with E hs he hw' hl'
    obtain ⟨hc',hy⟩ := hw'
    have hm : equiv (pos h (p E)) (pos h (point h (v E) hc')) := by rwa [pos_point]
    have hx : |(pos h (point h (v E) hc')).2| < 1/4 := by rwa [pos_point]
    have hr : |physical h (v E)| = |(p E).e| ∧ |coupling (v E).2| = |(p E).k| :=
      hm.small_abs hl' hx
    rw [physical_center hy.le] at hr
    exact ⟨hs,hc',hr⟩
  obtain ⟨a,b,h₀,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  obtain ⟨he,hc'⟩ := projection_lip (hp.mono (show Ioo a b ⊆ S from fun _ hE => (hI hE).1))
  refine ⟨K,Ioo a b,isOpen_Ioo.mem_nhds h₀,
    signed_lip ordConnected_Ioo he ?_ (fun _ hE => (hI hE).2.2.1),
    signed_lip ordConnected_Ioo hc' ?_ (fun _ hE => (hI hE).2.2.2)⟩
  · exact fun E hE => ((energy_cont (hI hE).2.1).comp (f := v) hc.continuousAt).continuousWithinAt
  exact fun E hE => ((coupling_cont (hI hE).2.1.2.1).comp
    (f := fun E => (v E).2) hc.snd.continuousAt).continuousWithinAt


variable {G : ℕ → P → P} {A : ℕ → P → ℝ} {C ω : ℝ}

theorem Chain.regularChart (H : Chain G A (Gauss.ratios ω) (Gauss.digitPath ω) C)
    (hg : ∀ n, GraphLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n))
    (hr : ∀ n, RegularLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n))
    (hi : Irrational ω) (n : ℕ) (j : Z) :
    SignedChart G n j (Gauss.ratios ω (n+1)) ω := by
  have hu : Continuous (arc G (n+1) ∘ parameter) := (H.continuous _).comp
    (show Continuous parameter by unfold parameter; fun_prop)
  have hm (E : ℝ) (hE : E ∈ domain G n j) :
      ∃ (K : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 E ∧ LipschitzOnWith K (outputEnergy G n j) S ∧
        LipschitzOnWith K (outputCoupling G n j) S :=
    ((H.regular hr (n+1) E).shift j).output (hu.sub continuous_const) hE
  apply H.signedChart hg hi
  · intro E hE
    obtain ⟨K,S,hS,he,_⟩ := hm E hE
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,he⟩
  intro E hE
  obtain ⟨K,S,hS,_,hk⟩ := hm E hE
  exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hk⟩


end CriticalAMO.Winding
