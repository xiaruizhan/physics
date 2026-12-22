module

public import AA_OrientationOrdinary
public import AA_W1Surface
public import AA_W4Deck
public import AA_W10Band
public import AA_PlaneDeck

/-! # The physical label in every ordinary gauge and the oriented W5 step -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Matrix LabelLattice PlaneWind RealWinding
open Monodromy (Point)
open Tangent (Mat)
open Complex (I)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

variable {h h' : ℝ} {p q : Point} {L M : P → ℝ}

theorem Match.of_angle {a b : ℝ} {j n : ℤ} (ht : a = b + j*π*h + n*π) :
    Match h (-a/π) (-b/π) := by
  refine ⟨(-n,-j),?_⟩
  simp only [weight,Int.cast_neg,ht]
  field_simp
  ring

theorem Match.of_shift (hl : Shift L h) (x : P) (j : Z) :
    Match h (L (x + embed j)) (L x) := ⟨j,by rw [hl,add_sub_cancel_left]⟩

namespace Decode

theorem match_J (h : ℝ) (p : Point) :
    Match h (Chart.label h (J p)) (Chart.label h p) := by
  obtain ⟨a,ha⟩ := degree (Chart.loop p) (Chart.loop (J p)) (j:=0) (h:=h) (α:=1/2)
    (B:=fun _ => 1) (b:=fun _ => 0) continuous_const (fun _ => Direct.one) continuous_const
    (by simp) (by simp) (fun x => by
      right
      rw [mul_one,one_mul,Chart.loop_A,Chart.loop_A]
      exact Chart.opposite (q:=J p) (p:=p) rfl rfl rfl x)
  exact Match.of_angle ha

theorem match_D (h : ℝ) (hk : p.k ≠ 0) :
    Match h (Chart.label h (D h p hk)) (Chart.label h p) := by
  let q := D h p hk
  have hs : q.s = Recip.turn h / p.s := by
    simp [q,D,fromPhase,Recip.turn,RotationJet.Angle.phase,Circle.coe_exp]
  have ht : q.k = -p.k⁻¹ := rfl
  have hsn : q.s ≠ 0 := norm_ne_zero_iff.mp (q.phase_unit.trans_ne one_ne_zero)
  have htn : (I*q.k:ℂ) ≠ 0 := by simp [ht,hk]
  have he : (q.e:ℂ) = ChartTransition.nextE (Recip.turn h) p.s (I*p.k) := by
    rw [ChartTransition.next_energy,(ChartTransition.surface_iff hsn htn).mp q.surface,hs,ht]
    simp [ChartTransition.energy,ChartTransition.nextS,ChartTransition.nextT,
      _root_.mul_inv_rev,div_eq_mul_inv]
    ring
  obtain ⟨_,ha⟩ := Recip.change_degree hk p.phase_unit p.surface he
    (Chart.loop p) (Chart.loop q) (fun _ => rfl)
    (fun x => by rw [← hs,← ht]; rfl)
  exact Match.of_angle ha

theorem match_small (hl : PhysicalLabel L h) (hk : |p.k| ≤ 1) :
    Match h (L (pos h p)) (Chart.label h p) := by
  have hcell (q : Point) (hz : pos h q ∈ cell) : L (pos h q) = Chart.label h q := by
    rw [hl.2 _ hz,cellLabel_eq h hz,point_pos hz]
  rcases cell_or_J h hk with hp|hp
  · rw [hcell p hp]
    exact Match.refl _ _
  have ht := ((J_pos h p).match_label hl.1).trans (Match.of_shift hl.1 _ _)
  rw [hcell _ hp] at ht
  exact ht.symm.trans (match_J _ _)

theorem match_label (hl : PhysicalLabel L h) (p : Point) :
    Match h (L (pos h p)) (Chart.label h p) := by
  rcases le_or_gt |p.k| 1 with hk|hk
  · exact match_small hl hk
  have hn := abs_pos.mp (zero_lt_one.trans hk)
  have hm := ((D_pos h hn).match_label hl.1).trans (Match.of_shift hl.1 _ _)
  have ht : |(D h p hn).k| ≤ 1 := by
    change |-p.k⁻¹| ≤ 1
    rw [abs_neg,abs_inv]
    exact inv_le_one_of_one_le₀ hk.le
  exact hm.symm.trans ((match_small hl ht).trans (match_D _ hn))

end Decode
end CriticalAMO.Winding

namespace CriticalAMO.Orientation
open Winding LabelLattice RealWinding
open Monodromy (Point)
open Tangent (Mat)

variable {h h' E : ℝ} {s t : ℂ} {p q : Point} {A : ℂ → Mat} {L M : P → ℝ}

theorem Oriented.at_pos (a : Oriented h A p q s t E) (hl : PhysicalLabel L h)
    (hm : PhysicalLabel M h') : OrientedAt h h' (L (Decode.pos h p)) (M (Decode.pos h' q)) := by
  obtain ⟨B,hB,hb⟩ := a.negative
  refine ⟨_,_,_,_,hB,hb,?_,?_⟩
  · simpa only [Chart.label,Winding.rotation,neg_div] using Decode.match_label hl p
  simpa only [Chart.label,Winding.rotation,neg_div] using Decode.match_label hm q

end CriticalAMO.Orientation
