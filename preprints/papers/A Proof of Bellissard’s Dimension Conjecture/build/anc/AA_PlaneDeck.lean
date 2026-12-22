module

public import AA_WindingLattice
public import AA_PlaneLift
public import Mathlib.Topology.Algebra.Module.Cardinality
public import Mathlib.Topology.Compactness.Lindelof

/-! # Deck action from pointwise data off a countable set, without global injectivity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.PlaneWind
open Set Function LabelLattice Winding
open scoped Topology

variable {S : Set P} {F : P → P}

def LocalAway (F : P → P) (S : Set P) :=
  ∀ p ∉ S, ∃ s ∈ 𝓝 p, InjOn F s

def DeckAway (F : P → P) (S : Set P) :=
  ∀ p ∉ S, ∀ j, ∃ z, F (p + embed j) = F p + embed z ∨ F (p + embed j) = -F p + embed z

theorem LocalAway.fiber (hi : LocalAway F S) (hs : S.Countable) (y : P) :
    {p | F p = y}.Countable := by
  let T := {p | p ∉ S ∧ F p = y}
  have hT : T.Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨s,hs,hin⟩ := hi x hx.1
    obtain ⟨U,hsub,ho,hu⟩ := mem_nhds_iff.mp hs
    refine ⟨U,ho,Set.ext fun z => ?_⟩
    exact ⟨fun h => hin (hsub h.1) (hsub hu) (h.2.2.trans hx.2.symm),
      fun h => (mem_singleton_iff.mp h).symm ▸ (show x ∈ U ∩ T from ⟨hu,hx⟩)⟩
  exact (hs.union hT).mono fun p hp => or_iff_not_imp_left.mpr fun h => ⟨h,hp⟩

theorem LocalAway.double (hi : LocalAway F S) : LocalAway (fun p => F p + F p) S := by
  intro p hp
  obtain ⟨s,hs,hj⟩ := hi p hp
  refine ⟨s,hs,fun x hx y hy he => hj hx hy ?_⟩
  apply Prod.ext
  · have h := congrArg Prod.fst he; simp only [Prod.fst_add] at h; linarith
  · have h := congrArg Prod.snd he; simp only [Prod.snd_add] at h; linarith

theorem lattice_closed : IsClosed (range embed) := by
  change IsClosed (range (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ)))
  rw [range_prodMap]
  exact Real.isClosed_range_intCast.prod Real.isClosed_range_intCast

theorem uniform_sign (hc : Continuous F) (hs : S.Countable)
    (hi : LocalAway F S) (hd : DeckAway F S) (j : Z) :
    (∀ p, F (p + embed j) - F p ∈ range embed) ∨
      (∀ p, F (p + embed j) + F p ∈ range embed) := by
  let T := fun p => F (p + embed j)
  let U := (fun p => T p - F p) ⁻¹' range embed
  let V := (fun p => T p + F p) ⁻¹' range embed
  have ht : Continuous T := hc.comp (continuous_id.add continuous_const)
  have hu : IsClosed U := lattice_closed.preimage (ht.sub hc)
  have hv : IsClosed V := lattice_closed.preimage (ht.add hc)
  have hcount : (S ∪ (U ∩ V)).Countable := by
    refine hs.union ((countable_iUnion (fun j => hi.double.fiber hs (embed j))).mono ?_)
    rintro p ⟨⟨z,hz⟩,⟨w,hw⟩⟩
    refine mem_iUnion.mpr ⟨w-z,?_⟩
    change F p + F p = embed (w-z)
    rw [show embed (w-z) = embed w - embed z by ext <;> simp [embed],hw,hz]
    change F p + F p = T p + F p - (T p - F p)
    abel
  have hsub : (S ∪ (U ∩ V))ᶜ ⊆ U ∪ V := by
    intro p hp
    obtain ⟨z,hz|hz⟩ := hd p (fun h => hp (.inl h)) j
    · exact .inl ⟨z,((sub_eq_iff_eq_add').mpr hz).symm⟩
    · exact .inr ⟨z,by change embed z = F (p + embed j) + F p; rw [hz]; abel⟩
  have hr : 1 < Module.rank ℝ P :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [P,Module.finrank_prod])
  have hconn := (hcount.isConnected_compl_of_one_lt_rank hr).isPreconnected
  have hdense := (hcount.dense_compl ℝ).closure_eq
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hu hv hsub
    (eq_empty_iff_forall_notMem.mpr fun _ h => h.1 (.inr h.2)) with h | h
  · left
    intro p
    exact closure_minimal h hu (show p ∈ closure (S ∪ (U ∩ V))ᶜ by rw [hdense]; trivial)
  · right
    intro p
    exact closure_minimal h hv (show p ∈ closure (S ∪ (U ∩ V))ᶜ by rw [hdense]; trivial)

theorem constant_lattice {G : P → P} (hc : Continuous G)
    (hr : ∀ p, G p ∈ range embed) : ∃ z, ∀ p, G p = embed z := by
  obtain ⟨z,hz⟩ := hr 0
  refine ⟨z,fun p => ?_⟩
  rw [hz]
  exact (countable_range embed).isTotallyDisconnected _
    (show G '' univ ⊆ range embed from image_subset_iff.mpr fun x _ => hr x)
    (isPreconnected_univ.image G hc.continuousOn)
    (mem_image_of_mem G (mem_univ p)) (mem_image_of_mem G (mem_univ 0))

variable {L M : P → ℝ} {h h' c : ℝ} {d : ℤ}

/-- The reflected case would force a twice-periodic orbit; the label
drift rules it out for any nonzero source translation. -/
theorem law (hc : Continuous F) (hs : S.Countable)
    (hi : LocalAway F S) (hd : DeckAway F S)
    (hL : Shift L h) (hM : Shift M h') (hh : h ≠ 0) (ha : h⁻¹ = d + h')
    (hirr : Irrational h') (hr : ∀ p, M (F p) = L p / h + c)
    (p : P) (j : Z) :
    F (p + embed j) = F p + embed (step d j) := by
  have ht : Continuous (fun p => F (p + embed j)) := hc.comp (continuous_id.add continuous_const)
  rcases uniform_sign hc hs hi hd j with h | h
  · obtain ⟨z,hz⟩ := constant_lattice (ht.sub hc) h
    have hzp : F (p + embed j) = F p + embed z := sub_eq_iff_eq_add'.mp (hz p)
    have he := hr (p + embed j)
    rw [hzp, hM, hr, hL, add_div] at he
    have hstep : z = step d j := by
      apply weight_injective hirr
      rw [weight_step hh ha]
      linarith
    rw [hzp, hstep]
  · obtain ⟨z,hz⟩ := constant_lattice (ht.add hc) h
    have he : F ((p + embed j) + embed j) = F p := by
      apply add_right_cancel (b := F (p + embed j))
      exact (hz (p + embed j)).trans ((hz p).symm.trans (add_comm _ _))
    have hw := hr ((p + embed j) + embed j)
    rw [he, hr, hL, hL, add_div, add_div] at hw
    have hstep : step d j = 0 := by
      apply weight_injective hirr
      rw [weight_step hh ha, show weight h' 0 = 0 by simp [weight]]
      linarith
    have hj : j = 0 := by
      have h₁ : j.1 = 0 := congrArg Prod.snd hstep
      have h₂ : d * j.1 + j.2 = 0 := congrArg Prod.fst hstep
      exact Prod.ext h₁ (by simpa [h₁] using h₂)
    rw [hstep,hj,show embed 0 = 0 by ext <;> simp [embed], add_zero, add_zero]

theorem oriented (hc : Continuous F) (hs : S.Countable)
    (hi : LocalAway F S) (hd : DeckAway F S)
    (hL : Shift L h) (hM : Shift M h') (hl : Continuous L) (hm : Continuous M)
    (hh : 0 < h) (ha : h⁻¹ = d + h') (ht : h' ∈ Ico (0:ℝ) 1) (hirr : Irrational h')
    (hp : ∀ p ∉ S, OrientedAt h h' (L p) (M (F p))) :
    (∀ p, M (F p) = L p / h + (M (F 0) - L 0 / h)) ∧
    ∀ p j, F (p + embed j) = F p + embed (step d j) := by
  have hu (p : P) : M (F p) = L p / h + (M (F 0) - L 0 / h) := by
    apply sub_eq_iff_eq_add'.mp
    apply countable_bias (h':=h') hc hl hm hs
    intro x hx
    obtain ⟨_,_,_,_,a,hb,hl',hm'⟩ := hp x hx
    exact a.positive_label hh ha ht hb hl' hm'
  exact ⟨hu,law hc hs hi hd hL hM hh.ne' ha hirr hu⟩

theorem same.match_label {p q : P} (he : same p q) (hM : Shift M h') :
    Match h' (M p) (M q) := by
  obtain ⟨k,rfl⟩ := he
  refine ⟨2*k,?_⟩
  rw [evenGrid,hM,add_sub_cancel_left]

theorem DeckAway.congr {G : P → P} (hd : DeckAway F S) (he : ∀ p, same (G p) (F p)) :
    DeckAway G S := by
  intro p hp j
  obtain ⟨i,hi⟩ := he p
  obtain ⟨k,hk⟩ := he (p + embed j)
  obtain ⟨z,hz | hz⟩ := hd p hp j
  · refine ⟨z+2*k-2*i, .inl ?_⟩
    rw [hi,hk,hz,show embed (z+2*k-2*i) = embed z + evenGrid k - evenGrid i by
      ext <;> simp [evenGrid,embed]]
    abel
  · refine ⟨z+2*k+2*i, .inr ?_⟩
    rw [hi,hk,hz,show embed (z+2*k+2*i) = embed z + evenGrid k + evenGrid i by
      ext <;> simp [evenGrid,embed]]
    abel

end CriticalAMO.PlaneWind
