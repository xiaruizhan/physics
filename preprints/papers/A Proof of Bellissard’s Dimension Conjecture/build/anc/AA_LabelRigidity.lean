module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rigidity of the lifted rotation label (FrontReferee §3)

A countable ambiguity and pointwise choice of sign in the label law are
enough. The proof never chooses oriented frames continuously across charts.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.LabelRigidity
open Set Function Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {f : X → ℝ} {g : Y → ℝ} {D : Set ℝ} {h : ℝ}

/-- A continuous surjection from a path-connected space onto the line
detects continuity. Restrict to a compact path crossing each test value. -/
theorem continuous_factor [PathConnectedSpace X] (hf : Continuous f)
    (hs : Surjective f) {B : ℝ → ℝ} (hc : Continuous (B ∘ f)) : Continuous B := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨x, hx⟩ := hs (t - 1)
  obtain ⟨y, hy⟩ := hs (t + 1)
  obtain ⟨p⟩ := PathConnectedSpace.joined x y
  have hq : IsQuotientMap (rangeFactorization (f ∘ p)) :=
    .of_surjective_continuous rangeFactorization_surjective
      (hf.comp p.continuous).rangeFactorization
  have hb : ContinuousOn B (range (f ∘ p)) := by
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
    exact hc.comp p.continuous
  apply hb.continuousAt
  have hI := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
    (hf.comp p.continuous).continuousOn
  simp only [comp_apply, p.source, p.target, hx, hy, image_univ] at hI
  exact Filter.mem_of_superset (Icc_mem_nhds (by linarith) (by linarith)) hI

private theorem eq_of_mapsTo_countable {s : Set X} (hs : IsPreconnected s)
    (hf : Continuous f) (hD : D.Countable) (hm : MapsTo f s D)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  exact hD.isTotallyDisconnected _ hm.image_subset (hs.image f hf.continuousOn)
    (mem_image_of_mem f hx) (mem_image_of_mem f hy)

private theorem eq_of_countable_or_injective {u v : ℝ → ℝ}
    (hu : Continuous u) (hv : Injective v) (hD : D.Countable)
    (hr : ∀ t, u t ∈ D ∨ v t ∈ D) (t : ℝ) : u t = u 0 := by
  refine eq_of_mapsTo_countable isPreconnected_univ hu
    (hD.union ((hD.preimage hv).image u)) ?_ (mem_univ t) (mem_univ 0)
  intro x _
  exact (hr x).imp_right fun hx => ⟨x, hx, rfl⟩

/-- A continuous injection cannot switch between the two signed slope
laws modulo a countable set, even when that set is dense. -/
theorem signed_affine {B : ℝ → ℝ} (hb : Continuous B) (hi : Injective B)
    (hh : 0 < h) (hD : D.Countable)
    (hr : ∀ t, B t - t / h ∈ D ∨ B t + t / h ∈ D) :
    B 0 ∈ D ∧ ((∀ t, B t = t / h + B 0) ∨ (∀ t, B t = -(t / h) + B 0)) := by
  refine ⟨by simpa using hr 0, ?_⟩
  have hd : StrictMono (fun t : ℝ => t / h) := fun _ _ hlt =>
    div_lt_div_of_pos_right hlt hh
  rcases hb.strictMono_of_inj hi with hinc | hdec
  · left
    have hm : StrictMono (fun t => B t + t / h) := fun _ _ hlt =>
      add_lt_add (hinc hlt) (hd hlt)
    intro t
    have he := eq_of_countable_or_injective (hb.sub (continuous_id.div_const h))
      hm.injective hD hr t
    change B t - t / h = B 0 - 0 / h at he
    rw [zero_div] at he
    linarith
  · right
    have hm : StrictAnti (fun t => B t - t / h) := fun _ _ hlt =>
      sub_lt_sub (hdec hlt) (hd hlt)
    intro t
    have he := eq_of_countable_or_injective (hb.add (continuous_id.div_const h))
      hm.injective hD (fun x => (hr x).symm) t
    change B t + t / h = B 0 + 0 / h at he
    rw [zero_div] at he
    linarith

/-- The pointwise relation determines precisely the same fibers,
including all points lying in a plateau. -/
theorem same_fibers {u : X → ℝ} (hf : Continuous f) (hu : Continuous u)
    (hcf : ∀ t, IsPreconnected (f ⁻¹' {t}))
    (hcu : ∀ t, IsPreconnected (u ⁻¹' {t}))
    (hh : 0 < h) (hD : D.Countable)
    (hr : ∀ x, u x - f x / h ∈ D ∨ u x + f x / h ∈ D)
    (x y : X) : f x = f y ↔ u x = u y := by
  constructor
  · intro hxy
    refine eq_of_mapsTo_countable (hcf (f y)) hu
      ((hD.image (fun d => d + f y / h)).union (hD.image (fun d => d - f y / h)))
      ?_ (x := x) (y := y) hxy rfl
    intro z hz
    change f z = f y at hz
    rcases hr z with ha | ha
    · exact Or.inl ⟨_, ha, by rw [hz]; ring⟩
    · exact Or.inr ⟨_, ha, by rw [hz]; ring⟩
  · intro hxy
    apply (div_left_inj₀ hh.ne').mp
    refine eq_of_mapsTo_countable (hcu (u y)) (hf.div_const h)
      ((hD.image (fun d => u y - d)).union (hD.image (fun d => d - u y)))
      ?_ (x := x) (y := y) hxy rfl
    intro z hz
    change u z = u y at hz
    rcases hr z with ha | ha
    · exact Or.inl ⟨_, ha, by rw [hz]; ring⟩
    · exact Or.inr ⟨_, ha, by rw [hz]; ring⟩

/-- (R1) forces an affine law with a single global sign. No continuous
section of the labels is needed, and the target is not assumed surjective. -/
theorem exists_affine [PathConnectedSpace X] (F : X ≃ₜ Y)
    (hf : Continuous f) (hg : Continuous g) (hs : Surjective f)
    (hcf : ∀ t, IsPreconnected (f ⁻¹' {t}))
    (hcg : ∀ t, IsPreconnected (g ⁻¹' {t}))
    (hh : 0 < h) (hD : D.Countable)
    (hr : ∀ x, g (F x) - f x / h ∈ D ∨ g (F x) + f x / h ∈ D) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∀ x, g (F x) = B (f x)) ∧ B 0 ∈ D ∧
      ((∀ t, B t = t / h + B 0) ∨ (∀ t, B t = -(t / h) + B 0)) := by
  have hu := hg.comp F.continuous
  have he := same_fibers hf hu hcf
    (fun t => F.isPreconnected_preimage.mpr (hcg t)) hh hD hr
  obtain ⟨s, hs'⟩ := hs.hasRightInverse
  let B := fun t => g (F (s t))
  have hfac : ∀ x, g (F x) = B (f x) :=
    fun x => (he x (s (f x))).mp (hs' (f x)).symm
  have hc : Continuous B := continuous_factor hf hs (by rwa [show B ∘ f = g ∘ F from
    funext fun x => (hfac x).symm])
  have hi : Injective B := by
    intro a b hab
    exact (hs' a).symm.trans (((he (s a) (s b)).mpr hab).trans (hs' b))
  refine ⟨B, hc, hfac, signed_affine hc hi hh hD ?_⟩
  intro t
  have ht := hr (s t)
  rwa [hs' t] at ht

variable {L M : ℝ × ℝ → ℝ} {r s : ℝ → ℝ} {C K : ℝ}

/-- A horizontal slice crosses every label, including exceptional values. -/
theorem horizontal_surjective (hL : Continuous L)
    (hb : ∀ p, |L p - (p.1 + r p.2)| ≤ C) (y : ℝ) :
    Surjective (fun x => L (x, y)) := by
  intro t
  let a := t - r y - C
  let b := t - r y + C
  have ha : L (a, y) ≤ t := by
    have h := (abs_le.mp (hb (a, y))).2
    dsimp [a] at *
    linarith
  have hc : t ≤ L (b, y) := by
    have h := (abs_le.mp (hb (b, y))).1
    dsimp [b] at *
    linarith
  obtain ⟨x, _, hx⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    (hL.comp (Continuous.prodMk_left y)).continuousOn (show t ∈ Icc (L (a, y)) (L (b, y))
      from ⟨ha, hc⟩)
  exact ⟨x, hx⟩

/-- Retaining height makes the label map proper, despite possible plateaus. -/
theorem proper_label_height (hL : Continuous L) (hr : Continuous r)
    (hb : ∀ p, |L p - (p.1 + r p.2)| ≤ C) :
    IsProperMap (fun p => (L p, p.2)) := by
  have hH := hL.prodMk continuous_snd
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hH, ?_⟩
  intro A hA
  let G : (ℝ × ℝ) × ℝ → ℝ × ℝ := fun q => (q.1.1 - r q.1.2 - q.2, q.1.2)
  have hG : Continuous G := by
    exact ((continuous_fst.fst.sub (hr.comp continuous_fst.snd)).sub
      continuous_snd).prodMk continuous_fst.snd
  refine ((hA.prod (isCompact_Icc (a := -C) (b := C))).image hG).of_isClosed_subset
    (hA.isClosed.preimage hH) ?_
  intro p hp
  refine ⟨((L p, p.2), L p - (p.1 + r p.2)), ⟨hp, abs_le.mp (hb p)⟩, ?_⟩
  apply Prod.ext
  · dsimp [G]
    ring
  · rfl

/-- Each complete level set is connected. The drift in the vertical
variable need only be continuous, not linear or bounded. -/
theorem connected_level (hL : Continuous L) (hr : Continuous r)
    (hb : ∀ p, |L p - (p.1 + r p.2)| ≤ C)
    (hm : ∀ y, Monotone (fun x => L (x, y))) (t : ℝ) :
    IsConnected (L ⁻¹' {t}) := by
  let H := fun p : ℝ × ℝ => (L p, p.2)
  have hfib : ∀ z, IsConnected (H ⁻¹' {z}) := by
    rintro ⟨u, y⟩
    let A := {x : ℝ | L (x, y) = u}
    have hA : IsConnected A := by
      obtain ⟨x, hx⟩ := horizontal_surjective hL hb y u
      refine ⟨⟨x, hx⟩, isPreconnected_iff_ordConnected.mpr ⟨?_⟩⟩
      intro a ha b hb' z hz
      exact le_antisymm ((hm y hz.2).trans (le_of_eq hb'))
        ((le_of_eq (Eq.symm ha)).trans (hm y hz.1))
    have hset : H ⁻¹' {(u, y)} = (fun x => (x, y)) '' A := by
      ext ⟨x, v⟩
      simp [H, A, eq_comm (a := v)]
      rintro rfl
      rfl
    rw [hset]
    exact hA.image _ (Continuous.prodMk_left y).continuousOn
  have hsur : Surjective H := fun z => (hfib z).nonempty
  have hq := (proper_label_height hL hr hb).isClosedMap.isQuotientMap
    (hL.prodMk continuous_snd) hsur
  have hk : IsConnected (H ⁻¹' ({t} ×ˢ (univ : Set ℝ))) :=
    hq.isCoinducing.isConnected_preimage_of_isClosed hfib
      (isClosed_singleton.prod isClosed_univ) (isConnected_singleton.prod isConnected_univ)
  simpa [H, Set.preimage, Set.prod] using hk

/-- Plane version of (W5) up to the deck sign and additive constant.
Both levels may contain nontrivial horizontal intervals. -/
theorem plane_affine (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hL : Continuous L) (hM : Continuous M) (hr : Continuous r) (hs : Continuous s)
    (hb : ∀ p, |L p - (p.1 + r p.2)| ≤ C)
    (hb' : ∀ p, |M p - (p.1 + s p.2)| ≤ K)
    (hm : ∀ y, Monotone (fun x => L (x, y)))
    (hm' : ∀ y, Monotone (fun x => M (x, y)))
    (hh : 0 < h) (hD : D.Countable)
    (hR : ∀ p, M (F p) - L p / h ∈ D ∨ M (F p) + L p / h ∈ D) :
    ∃ B : ℝ → ℝ, Continuous B ∧ (∀ p, M (F p) = B (L p)) ∧ B 0 ∈ D ∧
      ((∀ t, B t = t / h + B 0) ∨ (∀ t, B t = -(t / h) + B 0)) := by
  have hsur : Surjective L := by
    intro t
    obtain ⟨x, hx⟩ := horizontal_surjective hL hb 0 t
    exact ⟨(x, 0), hx⟩
  exact exists_affine F hL hM hsur
    (fun t => (connected_level hL hr hb hm t).isPreconnected)
    (fun t => (connected_level hM hs hb' hm' t).isPreconnected) hh hD hR

/-- The normalized label identity in (W5). The left/right alternative
selects a *single* lift for the whole plane. Here the countable group
and the two linear drifts are explicit. -/
theorem plane_normalized {h' : ℝ} (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hL : Continuous L) (hM : Continuous M)
    (hb : ∀ p, |L p - (p.1 + h * p.2)| ≤ C)
    (hb' : ∀ p, |M p - (p.1 + h' * p.2)| ≤ K)
    (hm : ∀ y, Monotone (fun x => L (x, y)))
    (hm' : ∀ y, Monotone (fun x => M (x, y)))
    (hh : 0 < h) (hL0 : L 0 = 0) (hM0 : M (F 0) = 0)
    (hodd : ∀ p, M (-p) = -M p)
    (hR : ∀ p, ∃ m n : ℤ, M (F p) - L p / h = m + h' * n ∨
      M (F p) + L p / h = m + h' * n) :
    (∀ p, M (F p) = L p / h) ∨ (∀ p, M (-(F p)) = L p / h) := by
  let G := range (fun z : ℤ × ℤ => (z.1 : ℝ) + h' * z.2)
  have hr : ∀ p, M (F p) - L p / h ∈ G ∨ M (F p) + L p / h ∈ G := by
    intro p
    obtain ⟨m, n, he | he⟩ := hR p
    · exact Or.inl ⟨(m, n), he.symm⟩
    · exact Or.inr ⟨(m, n), he.symm⟩
  obtain ⟨B, _, he, _, ha⟩ := plane_affine F hL hM (continuous_const.mul continuous_id)
    (continuous_const.mul continuous_id) hb hb' hm hm' hh (countable_range _) hr
  have h0 : B 0 = 0 := by
    simpa only [hL0, hM0] using (he 0).symm
  rcases ha with hp | hn
  · left
    intro p
    rw [he p, hp, h0, add_zero]
  · right
    intro p
    rw [hodd, he p, hn, h0, add_zero, neg_neg]

end CriticalAMO.LabelRigidity
