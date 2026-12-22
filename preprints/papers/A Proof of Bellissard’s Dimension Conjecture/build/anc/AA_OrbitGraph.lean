module

public import AA_W1Orbit
public import AA_ChartInvolution

/-! # Decoded finite graph data imply the two graph interfaces -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind Monodromy
open Monodromy.Exterior (coord)
open RealWinding.Recip (turn)
open SmoothCylinder (half)
open Complex (I)
open scoped ComplexConjugate

variable {F : P → P} {h h' : ℝ} {p q a b : Point}

/-- The local graph only fixes an output up to sign and integer translation. -/
def Decodes (h h' : ℝ) (F : P → P) :=
  ∀ x ∈ cell, ∃ v w : Point, equiv x (pos h v) ∧
    ChartGraph h (coord v) (.inl (coord w)) ∧ equiv (pos h' w) (F x)

theorem Decodes.graph (hf : Decodes h h' F) : GraphLift h h' F := by
  intro x hx y hy j he
  obtain ⟨v,w,hv,hg,hw⟩ := hf x hx
  refine ⟨v,w,orbit_iff.mpr ?_,hg,orbit_iff.mpr ?_⟩
  · rw [pos_point hx]
    exact hv
  rw [pos_point hy]
  exact hw.trans (equiv.symm ⟨j,.inl he⟩)

theorem Decodes.height_of_unique (hf : Decodes h h' F)
    (hu : ∀ a b v w : Point, ChartOrbit h a b →
      ChartGraph h (coord a) (.inl (coord v)) → ChartGraph h (coord b) (.inl (coord w)) →
      ChartOrbit h' v w) :
    HeightLift h F := by
  intro x hx q hg hq
  obtain ⟨v,w,hv,hg',hw⟩ := hf x hx
  have ha : ChartOrbit h (point h x hx) v := orbit_iff.mpr (by rw [pos_point hx]; exact hv)
  exact ((orbit_forward (hu _ _ _ _ ha hg hg')).trans hw).height_lift hq

theorem coord_J (p : Point) : coord (J p) = -coord p := by simp [coord,J]

theorem sign_turn (x : ℝ) (n : ℕ) : turn (x+n) = turn x ∨ turn (x+n) = -turn x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc,RealWinding.Recip.turn_one]
    rcases ih with he|he <;> simp [he]

theorem half_turn (h : ℝ) :
    half h 1 = turn (Gauss.step h) ∨ half h 1 = -turn (Gauss.step h) := by
  have he : half h 1 = turn (Gauss.step h + Gauss.digit h) := by
    rw [Gauss.step,sub_add_cancel,half,turn,Complex.ofReal_inv]
    congr 1
    ring
  rw [he]
  exact sign_turn _ _

theorem coord_unique (hn : (coord p).1 ≠ 0) (he : (coord p).1 = (coord q).1) :
    coord p = coord q := by
  have hp (r : Point) (hr : (coord r).1 ≠ 0) :
      (coord r).2 = ChartTransition.ordinate (coord r).1 := by
    change r.s*(I*r.k) ≠ 0 at hr
    apply Complex.ofReal_injective
    rw [coord,ChartTransition.ordinate_eq_energy r.phase_unit (by simp)]
    exact (ChartTransition.surface_iff (left_ne_zero_of_mul hr)
      (right_ne_zero_of_mul hr)).mp r.surface
  exact Prod.ext he (by rw [hp p hn,hp q (he ▸ hn),he])

theorem graph_J_orbit (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ChartGraph h (coord p) (.inl (coord a)))
    (hb : ChartGraph h (-coord p) (.inl (coord b))) :
    ChartOrbit (Gauss.step h) a b := by
  have he := ha.reciprocal hb hh hd
  have hn := mul_ne_zero_iff.mp (he.trans_ne (SmoothCylinder.half_ne _ _))
  have hk : a.k ≠ 0 := fun e => hn.1 (by simp [coord,e])
  have hb' : (coord b).1 = half h 1 / (coord a).1 :=
    (eq_div_iff hn.1).mpr ((mul_comm _ _).trans he)
  have he' := D_coord (Gauss.step h) hk
  rw [← turn_eq] at he'
  rcases half_turn h with hx|hx
  · rw [hx,← he'] at hb'
    exact (orbit_D _ hk).trans (.same (coord_unique hn.2 hb').symm)
  rw [hx,neg_div,← he'] at hb'
  refine ((orbit_D _ hk).trans (orbit_J _ _)).trans (.same (coord_unique hn.2 ?_).symm)
  rw [coord_J]
  exact hb'

end CriticalAMO.Winding.Decode
