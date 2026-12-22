module

public import AA_CenterGlobal
public import AA_CenterCount
import Mathlib.Data.Fintype.Sort

/-! # Order-preserving transport of all the centers along an interval -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Continuation RotationJet Set
open scoped NNReal

variable {C : Chart} {q : ℕ} {a b r x y ε : ℝ} {L : ℝ≥0} {J : Set ℝ}

def fiber (C : Chart) (r : ℝ) (q : ℕ) (a : ℝ) : Set ℝ := {x | (a,x) ∈ locus C r q}

structure Motion (C : Chart) (r : ℝ) (q : ℕ) (L : ℝ≥0) (a b : ℝ) where
  graph : fiber C r q a → ℝ → ℝ
  branch : ∀ x : fiber C r q a, Branch C r q L a b x (graph x)
  transport : ∀ t ∈ uIcc a b, fiber C r q a ≃o fiber C r q t
  eval : ∀ t (ht : t ∈ uIcc a b) x, (transport t ht x : ℝ) = graph x t

theorem motion_of_branches
    (hb : ∀ y ∈ uIcc a b, ∀ z ∈ uIcc a b, ∀ x : fiber C r q y,
      ∃ g, Branch C r q L y z x g) : Nonempty (Motion C r q L a b) := by
  choose g hg using hb a left_mem_uIcc b right_mem_uIcc
  have sub (t : ℝ) (ht : t ∈ uIcc a b) (x : fiber C r q a) :
      SectionOn (locus C r q) (uIcc t a) (g x) := by
    have hsub := uIcc_subset_uIcc ht left_mem_uIcc
    exact ⟨(hg x).graph.cont.mono hsub, fun s hs => (hg x).graph.mem s (hsub hs)⟩
  have inj (t : ℝ) (ht : t ∈ uIcc a b) : Function.Injective (fun x => g x t) := by
    intro x y he
    obtain ⟨f, hf⟩ := hb t ht a left_mem_uIcc ⟨g x t, (hg x).graph.mem t ht⟩
    have ex := hf.unique (g x) rfl (sub t ht x) right_mem_uIcc
    have ey := hf.unique (g y) he.symm (sub t ht y) right_mem_uIcc
    exact Subtype.ext (((hg x).start.symm.trans ex.symm).trans (ey.trans (hg y).start))
  have mono (t : ℝ) (ht : t ∈ uIcc a b) : StrictMono (fun x => g x t) := by
    intro x y hxy
    apply sub_pos.mp
    refine isPreconnected_uIcc.lt_of_ne ((hg y).graph.cont.sub (hg x).graph.cont)
      (fun s hs => sub_ne_zero.mpr ((inj s hs).ne hxy.ne')) ⟨a,left_mem_uIcc,?_⟩ ht
    simpa [(hg y).start, (hg x).start] using (sub_pos.mpr (show x.val < y.val from hxy))
  have iso (t : ℝ) (ht : t ∈ uIcc a b) :
      ∃ F : fiber C r q a ≃o fiber C r q t, ∀ x, (F x : ℝ) = g x t := by
    let e : fiber C r q a → fiber C r q t := fun x => ⟨g x t,(hg x).graph.mem _ ht⟩
    have hs : Function.Surjective e := by
      intro y
      obtain ⟨f,hf⟩ := hb t ht a left_mem_uIcc y
      let x : fiber C r q a := ⟨f a,hf.graph.mem _ right_mem_uIcc⟩
      obtain ⟨w,hw⟩ := hb a left_mem_uIcc t ht x
      have hfx := hf.graph
      have hgx := sub t ht x
      rw [uIcc_comm] at hfx hgx
      have ex := hw.unique (g x) (hg x).start hgx right_mem_uIcc
      have ey := hw.unique f rfl hfx right_mem_uIcc
      exact ⟨x, Subtype.ext (ex.symm.trans (ey.trans hf.start))⟩
    have he : StrictMono e := fun _ _ h => mono t ht h
    exact ⟨he.orderIsoOfSurjective _ hs, fun _ => rfl⟩
  choose F hF using iso
  exact ⟨g,hg,F,hF⟩

theorem angle_motion (hJ : IsCompact J) (hn : 0 ∉ J) :
    ∃ L : ℝ≥0, ∀ {a b r : ℝ} {q : ℕ},
      0 < q → IsPrimitiveRoot (root r) q → uIcc a b ⊆ J →
      Nonempty (Motion Angle.chart r q L a b) := by
  obtain ⟨L,hL⟩ := angle_branches hJ hn
  refine ⟨L, ?_⟩
  intro a b r q hq hη hi
  exact motion_of_branches fun y hy z hz x =>
    hL hq hη ((uIcc_subset_uIcc hy hz).trans hi) x.property.2

theorem energy_motion (hε : ε^2 = 1) :
    ∃ L : ℝ≥0, ∀ {a b r : ℝ} {q : ℕ},
      0 < q → IsPrimitiveRoot (root r) q → (∀ y ∈ uIcc a b, |y| ≤ 1/8) →
      Nonempty (Motion (Energy.chart ε) r q L a b) := by
  obtain ⟨L,hL⟩ := energy_branches hε
  refine ⟨L, ?_⟩
  intro a b r q hq hη hk
  exact motion_of_branches fun y hy z hz x =>
    hL hq hη (fun t ht => hk _ (uIcc_subset_uIcc hy hz ht)) x.property

theorem harper_fiber (hε : ε^2 = 1) (r : ℝ) (q : ℕ) :
    fiber (Energy.chart ε) r q 0 = {x : ℝ | center (root r) q x ε 0 = 0} := by
  ext x
  have hs := Energy.surface (x := x) (k := 0) hε (by simp [Energy.r])
  change (Energy.chart ε).surface x 0 ∧ value (Energy.chart ε) r q (0,x) = 0 ↔ _
  rw [and_iff_right hs]
  simp [value, Energy.chart, Energy.phase, Energy.r]

theorem energy_count (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hε : ε^2 = 1) (ha : |a| ≤ 1/8) :
    Nat.card (fiber (Energy.chart ε) r q a) = q := by
  obtain ⟨L,hL⟩ := energy_motion hε
  have hb : ∀ y ∈ uIcc 0 a, |y| ≤ 1/8 := by
    intro y hy
    rw [mem_uIcc] at hy
    rw [abs_le] at ha ⊢
    rcases hy with h|h <;> constructor <;> linarith [h.1,h.2]
  obtain ⟨M⟩ := hL hq hη hb
  rw [← Nat.card_congr (M.transport a right_mem_uIcc).toEquiv, harper_fiber hε]
  obtain ⟨U,hU,hm⟩ := harper_centers hq hη (s := ε) (by exact_mod_cast hε)
  have he : {x : ℝ | center (root r) q x ε 0 = 0} = (U:Set ℝ) := Set.ext fun x => (hm x).symm
  rw [he, Nat.card_coe_set_eq]
  simpa using hU

/-- Ordered labels are valid simultaneously at *every* height, with
the same Lipschitz constant for all labels, periods and frequencies. -/
theorem energy_ordered (hε : ε^2 = 1) :
    ∃ L : ℝ≥0, ∀ {a b r : ℝ} {q : ℕ},
      0 < q → IsPrimitiveRoot (root r) q → (∀ y ∈ uIcc a b, |y| ≤ 1/8) →
      ∃ g : Fin q → ℝ → ℝ,
        (∀ j, Branch (Energy.chart ε) r q L a b (g j a) (g j)) ∧
        ∀ t ∈ uIcc a b, ∃ F : Fin q ≃o fiber (Energy.chart ε) r q t,
          ∀ j, (F j : ℝ) = g j t := by
  obtain ⟨L, hL⟩ := energy_motion hε
  refine ⟨L, ?_⟩
  intro a b r q hq hη hk
  obtain ⟨M⟩ := hL hq hη hk
  have hc := energy_count hq hη hε (hk a left_mem_uIcc)
  let := Nat.finite_of_card_ne_zero (hc.trans_ne hq.ne')
  let := Fintype.ofFinite (fiber (Energy.chart ε) r q a)
  rw [Nat.card_eq_fintype_card] at hc
  let e := monoEquivOfFin _ hc
  refine ⟨fun i => M.graph (e i), fun j => ?_, fun t ht =>
    ⟨e.trans (M.transport t ht), fun i => M.eval t ht (e i)⟩⟩
  dsimp only
  rw [(M.branch (e j)).start]
  exact M.branch (e j)

end CriticalAMO.Chambers
