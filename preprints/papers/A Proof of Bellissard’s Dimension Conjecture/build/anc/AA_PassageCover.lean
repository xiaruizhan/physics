module

public import AA_OrdinaryPassage
public import AA_OrientationOrdinary
public import AA_W1Surface
public import AA_ChartAntiSwitch

/-! # At least one of the two horizontal translates is ordinary -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Monodromy ChartChoice
open Winding.Decode (J)
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {h : ℝ} {p q : Point} {W : Family} {c : Build h p}

theorem passage_of_ordinary (hw : c.IsOrdinary W) (hh : 0 < h) :
    ∃ q : Point, Passage h p q := by
  obtain ⟨E,s,t,X,hs⟩ := ChartTransition.ordinary_standard p.phase_unit p.surface hh c.N
    (OrdinaryRigidity.framed hw) hw
  obtain ⟨q,hq⟩ := Orientation.ordinary c hh.ne' hw hs
  rw [normFrame_eq hw] at hq
  exact ⟨q,c,W,E,s,t,X,hw,hs,hq⟩

theorem passage_cover (hh : 0 < h) (hd : Gauss.SmallDivisor h) (p : Point) :
    ∃ q, Passage h p q ∨ Passage h (J p) q := by
  obtain ⟨c⟩ := construct p.phase_unit p.surface hh hd
  obtain ⟨d⟩ := construct (J p).phase_unit (J p).surface hh hd
  obtain ⟨u,hu⟩ := c.hits_exists p.phase_unit p.surface hh
  obtain ⟨v,hv⟩ := d.hits_exists (J p).phase_unit (J p).surface hh
  rcases u with u|u
  · obtain ⟨W,_,_,_,_,hw,_⟩ := hu
    obtain ⟨q,hq⟩ := passage_of_ordinary hw hh
    exact ⟨q,.inl hq⟩
  rcases v with v|v
  · obtain ⟨V,_,_,_,_,hv,_⟩ := hv
    obtain ⟨q,hq⟩ := passage_of_ordinary hv hh
    exact ⟨q,.inr hq⟩
  have he : ∀ ξ, edge p.e p.s p.k ξ * (1:Mat) =
      -(1 * edge (J p).e (J p).s (J p).k (-ξ)) :=
    fun ξ => by rw [mul_one,one_mul]; exact edge_neg _ _ _ _
  have h₀ : (1:Mat).det ≠ 0 := by simp
  obtain ⟨R,hR,hdiag,hg⟩ := relative_signed_germ c d hd h₀ he
  have ha : Signed c d 1 R := ⟨h₀,one_real,he,hR,hdiag,hg⟩
  obtain ⟨_,_,_,hA,hU⟩ := hu
  obtain ⟨_,_,_,hB,hV⟩ := hv
  exact (ha.anti_impossible hh hA hB hU hV).elim


end CriticalAMO.Stability
