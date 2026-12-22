module

public import AA_PassageMirror
public import AA_PassageCover
public import AA_StabilitySelect
public import AA_WindingEdge

/-! # Ordinary passage descends to the intrinsic graph, including both Harper representatives -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Monodromy ChartChoice Filter Metric
open Monodromy.Exterior (coord)
open Winding.Decode (flip)
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise Topology

variable {h : ℝ} {p q r : Point}

private theorem flip_alignment (c : Build h p) (d : Build h (flip p))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ R, Aligned c d signBasis R := by
  have hm : ∀ ξ, edge p.e p.s p.k ξ * signBasis =
      signBasis * edge (flip p).e (flip p).s (flip p).k ξ := by
    intro ξ
    simpa [Winding.Decode.flip] using edge_flip p.e (-p.s) (-p.k) ξ
  obtain ⟨R,_,hdiag,he⟩ := relative_outer c d hd signBasis_det hm
  refine ⟨R,signBasis_det,signBasis_real,fun z => hm (GaussianEnd.phase z),hdiag,?_⟩
  filter_upwards [near_phase hh he,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (lt_min c.D.pos d.D.pos))] with t ht hn z hz
  rw [mem_ball,dist_zero_right,← hz,lt_min_iff] at hn
  rw [d.split_top hn.2,c.split_top hn.1,← mul_assoc,ht z hz,mul_assoc,mul_assoc,hdiag]

theorem Passage.unique (a : Passage h p q) (b : Passage h p r) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : q = r := by
  obtain ⟨c,W,_,_,_,_,hw,_,ha⟩ := a
  obtain ⟨d,V,_,_,_,_,hv,_,hb⟩ := b
  have hc : Actual h p (c.D.F.lift W) := ⟨c,W,hw,rfl⟩
  have hd' : Actual h p (d.D.F.lift V) := ⟨d,V,hv,rfl⟩
  apply params_injective
  rw [← ha.readout,← hb.readout,hc.unique hd' hh hd]

theorem Passage.flip (a : Passage h p q) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    Passage h (Winding.Decode.flip p) (Winding.Decode.flip q) := by
  obtain ⟨c,W,_,_,_,_,hw,_,ha⟩ := a
  let r := Winding.Decode.flip p
  obtain ⟨d⟩ := construct r.phase_unit r.surface hh hd
  obtain ⟨_,hc⟩ := flip_alignment c d hh hd
  obtain ⟨v,hv⟩ := d.hits_exists r.phase_unit r.surface hh
  rcases v with v|v
  · obtain ⟨V,E,s,t,X,hV,hS,_⟩ := hv
    obtain ⟨u,hu⟩ := Orientation.ordinary d hh.ne' hV hS
    rw [normFrame_eq hV] at hu
    obtain ⟨L,_,he⟩ := hc.ordinary hw hV
    have hL : signBasis = L := by simpa only [origin hV,origin hw,mul_one,one_mul] using he 0
    subst L
    have hq : u = Winding.Decode.flip q :=
      params_injective (hu.readout.symm.trans (flip_readout he hw.lifted_det hV.lifted_det ha.readout))
    subst u
    exact ⟨d,V,E,s,t,X,hV,hS,hu⟩
  obtain ⟨_,_,_,hB,hV⟩ := hv
  exact (hc.mixed hw hB hV).elim

private theorem graph_normal (a : Passage h p q) (hn : p.k = 0 → p.s = -1) :
    ChartGraph h (coord p) (.inl (coord q)) := by
  obtain ⟨c,W,E,s,t,X,hw,hS,ha⟩ := a
  exact ⟨p.e,p.s,p.k,c,p.phase_unit,p.surface,hn,rfl,W,E,s,t,X,hw,hS,
    Prod.ext ha.parameter.symm ha.energy.symm⟩

theorem Passage.graph (a : Passage h p q) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ChartGraph h (coord p) (.inl (coord q)) := by
  have hn := (Winding.canonical_data p).2.2
  rcases Winding.Decode.coord_eq_iff.mp (Winding.canonical_coord p) with ht|ht
  · rw [ht] at hn
    exact graph_normal a hn
  rw [ht] at hn
  simpa only [Winding.Decode.flip_coord] using graph_normal (a.flip hh hd) hn

end CriticalAMO.Stability
