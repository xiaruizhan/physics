module

public import AA_DCompare
public import AA_OrbitGraph

/-! # U48: the signed reciprocal change of input negates the ordinary output -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Complex (I)
open RealWinding.Recip (turn turn_unit choose_phase)
open ChartTransition (nextE next_energy surface_iff)
open Exterior (coord)
open Winding.Decode (D J D_coord coord_unique turn_eq coord_J)
open scoped Real Matrix.Norms.Elementwise

variable {h : ℝ} {p q a b : Point}

theorem DGauge.data_exists (hk : p.k ≠ 0) (hs : q.s = turn h / p.s) (ht : q.k = -p.k⁻¹) :
    ∃ u, DGauge.Data h p.e q.e p.k p.s u := by
  have hsn : q.s ≠ 0 := norm_ne_zero_iff.mp (q.phase_unit.trans_ne one_ne_zero)
  have htn : (I*q.k:ℂ) ≠ 0 := by simp [ht,hk]
  have he : (q.e:ℂ) = nextE (turn h) p.s (I*p.k) := by
    rw [next_energy,(surface_iff hsn htn).mp q.surface,hs,ht]
    simp [ChartTransition.energy,ChartTransition.nextS,ChartTransition.nextT,
      _root_.mul_inv_rev,div_eq_mul_inv]
    ring
  obtain ⟨u,hu,hu'⟩ := choose_phase hk p.phase_unit (turn_unit h)
  exact ⟨u,hk,p.phase_unit,p.surface,he,hu,hu'⟩

theorem DGauge.hits (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hk : p.k ≠ 0) (hs : q.s = turn h / p.s) (ht : q.k = -p.k⁻¹)
    {c : Construction h p.e p.s p.k} {y : ℂ × ℝ} (hc : c.Hits (.inl y)) :
    ChartGraph h (coord q) (.inl (-y)) := by
  obtain ⟨u,hu⟩ := DGauge.data_exists hk hs ht
  obtain ⟨d⟩ := construct q.phase_unit q.surface hh hd
  obtain ⟨x,hx⟩ := d.hits_exists q.phase_unit q.surface hh
  have hn : q.k ≠ 0 := by simp [ht,hk]
  have hg : ChartGraph h (coord q) x :=
    ⟨q.e,q.s,q.k,d,q.phase_unit,q.surface,(fun e => (hn e).elim),rfl,hx⟩
  obtain ⟨W,E,r,t,X,hw,hw',rfl⟩ := hc
  cases q with
  | mk e' s' k' hs' he' =>
    dsimp only at hs ht
    subst s' k'
    cases x with
    | inl z =>
      obtain ⟨V,E',r',t',Y,hv,hv',rfl⟩ := hx
      rw [← hu.standard hh hd hw hv hw' hv']
      exact hg
    | inr E' =>
      obtain ⟨-,B,D,hb,v⟩ := hx
      exact (hu.mixed hh hd hw hb v).elim

theorem ChartGraph.reciprocal_input {y : ℂ × ℝ} (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hk : p.k ≠ 0) (hg : ChartGraph h (coord p) (.inl y)) :
    ChartGraph h (coord (D h p hk)) (.inl (-y)) := by
  obtain ⟨e,s,k,c,hs,hp,-,he,hc⟩ := hg
  let r : Point := ⟨e,s,k,hs,hp⟩
  have her : coord r = coord p := he
  have hn : (coord p).1 ≠ 0 := by
    have hs' : p.s ≠ 0 := norm_ne_zero_iff.mp (p.phase_unit.trans_ne one_ne_zero)
    simp [coord,hk,hs']
  have hr : r.k ≠ 0 := fun e => hn (by rw [← her]; simp [coord,e])
  have hq : coord (D h r hr) = coord (D h p hk) := by
    apply coord_unique
    · rw [D_coord,her,← turn_eq]
      exact div_ne_zero (RealWinding.Recip.turn_ne _) hn
    rw [D_coord,D_coord,her]
  rw [← hq]
  exact DGauge.hits (p:=r) (q:=D h r hr) (c:=c) hh hd hr
    (by rw [turn_eq]; rfl) rfl hc

end CriticalAMO.Monodromy
