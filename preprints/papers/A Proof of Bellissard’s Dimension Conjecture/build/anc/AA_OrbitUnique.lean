module

public import AA_DGraph

/-! # The output is single-valued modulo the chart orbit

At an intermediate point the original output may be a complementary
Harper point. An ordinary output still exists for the negated input.
Carrying both signs makes transitivity available on the entire orbit.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real LabelLattice PlaneWind Monodromy
open Monodromy.Exterior (coord)

variable {h : ℝ} {p q a b : Point} {F : P → P}

def hit (h : ℝ) (p a : Point) :=
  ChartGraph h (coord p) (.inl (coord a)) ∨ ChartGraph h (-coord p) (.inl (coord a))

theorem hit_exists (h : ℝ) (hh : 0 < h) (hd : Gauss.SmallDivisor h) (p : Point) :
    ∃ a, hit h p a := by
  obtain ⟨z,hz⟩ : ∃ z, ChartGraph h (coord p) z := by
    obtain ⟨he,hk,hs⟩ := canonical_data p
    rw [← canonical_coord p]
    exact ChartGraph.exists_of_parameters hh hd (canonical p).phase_unit (canonical p).surface hs
  cases z with
  | inl x =>
    obtain ⟨v,w,-,hw,-⟩ := graph_step hz
    change coord w = x at hw
    exact ⟨w,.inl (by rwa [hw])⟩
  | inr E =>
    exact ⟨harper E,.inr (by simpa [coord,harper,reciprocalPoint] using hz.sign hh hd)⟩

theorem hit_unique (hh : 0 < h) (hd : Gauss.SmallDivisor h) (ha : hit h p a) (hb : hit h p b) :
    ChartOrbit (Gauss.step h) a b := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact .same (Sum.inl.inj (ha.output_unique hb hh hd))
  · exact graph_J_orbit hh hd ha hb
  · exact (graph_J_orbit hh hd hb ha).symm
  exact .same (Sum.inl.inj (ha.output_unique hb hh hd))

theorem hit_J (ha : hit h p a) : hit h (J p) a := by
  rw [hit,coord_J,neg_neg,or_comm]
  exact ha

theorem hit_D (hh : 0 < h) (hd : Gauss.SmallDivisor h) (ha : hit h p a)
    (hk : p.k ≠ 0) : hit h (D h p hk) (J a) := by
  rw [hit,coord_J]
  rcases ha with ha|ha
  · exact .inl (ha.reciprocal_input hh hd hk)
  right
  have hb : ChartGraph h (coord (J p)) (.inl (coord a)) := by rwa [coord_J]
  have hx : D h (J p) hk = J (D h p hk) := by
    apply eq_of_fields
    · simp [D,fromPhase,J,div_neg]
    · simp [D,fromPhase,J,div_neg]
    rfl
  rw [← coord_J,← hx]
  exact hb.reciprocal_input (p:=J p) hh hd hk

theorem orbit_unique (hh : 0 < h) (hd : Gauss.SmallDivisor h) (ho : ChartOrbit h p q)
    (ha : hit h p a) (hb : hit h q b) : ChartOrbit (Gauss.step h) a b := by
  induction ho generalizing a b with
  | same he =>
    rw [hit,he] at ha
    exact hit_unique hh hd ha hb
  | @horizontal u v he hs hk =>
    have hv : v = J u := eq_of_fields he hs hk
    rw [hv] at hb
    exact hit_unique hh hd (hit_J ha) hb
  | @vertical u v hk hs ht =>
    have hv : v = D h u hk := by
      have hn : v.k ≠ 0 := by simp [ht,hk]
      have hs' : v.s = (D h u hk).s := by rw [hs,turn_eq]; rfl
      have ht' : v.k = (D h u hk).k := ht
      have he := AntiDecay.surface_im (D h u hk).phase_unit (D h u hk).surface
      rw [← ht',← hs',AntiDecay.surface_im v.phase_unit v.surface,neg_inj] at he
      exact eq_of_fields (mul_left_cancel₀ hn he) hs' ht'
    rw [hv] at hb
    exact (orbit_J _ a).trans (hit_unique hh hd (hit_D hh hd ha hk) hb)
  | symm _ ih => exact (ih hb ha).symm
  | @trans _ v _ _ _ ih ih' =>
    obtain ⟨w,hw⟩ := hit_exists h hh hd v
    exact (ih ha hw).trans (ih' hw hb)

theorem Decodes.height (hf : Decodes h (Gauss.step h) F) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : HeightLift h F :=
  hf.height_of_unique (fun _ _ _ _ ho ha hb => orbit_unique hh hd ho (.inl ha) (.inl hb))

end CriticalAMO.Winding.Decode
