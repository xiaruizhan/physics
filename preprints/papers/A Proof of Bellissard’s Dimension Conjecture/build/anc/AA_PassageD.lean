module

public import AA_DGraph
public import AA_OrdinaryPassage
public import AA_OrientationHalf

/-! # The oriented U48, including existence and the exact output sign

The positive real determinant of the reciprocal gauge preserves the
negative right normalizer used for the ordinary readout. Thus there
is no simultaneous sign flip in the new output, even over k' = 0.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Monodromy RealWinding RealUpper CriticalAMO.Orientation
open Winding.Decode (J D turn_eq)
open RealWinding.Recip (turn)
open Tangent (Mat)
open Complex (I)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h : ℝ} {p p' q q' : Point} {u : ℂ} {W W' : Family}

theorem D_ordinary (hk : p.k ≠ 0) (hs : p'.s = turn h / p.s) (ht : p'.k = -p.k⁻¹)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (c : Build h p) (d : Build h p') (hw : c.IsOrdinary W) :
    ∃ W', d.IsOrdinary W' := by
  obtain ⟨u,hu⟩ := DGauge.data_exists hk hs ht
  obtain ⟨x,hx⟩ := d.hits_exists p'.phase_unit p'.surface hh
  cases p' with
  | mk e' s' k' hs' he' =>
    dsimp only at hs ht
    subst s' k'
    cases x with
    | inl z =>
      obtain ⟨V,_,_,_,_,hv,_⟩ := hx
      exact ⟨V,hv⟩
    | inr E' =>
      obtain ⟨-,B,D₀,hb,v⟩ := hx
      exact (hu.mixed hh hd hw hb v).elim

theorem D_ordinary_ratio (hk : p.k ≠ 0) (hs : p'.s = turn h / p.s) (ht : p'.k = -p.k⁻¹)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (c : Build h p) (d : Build h p') (hw : c.IsOrdinary W) (hw' : d.IsOrdinary W') :
    ∃ u : ℂ, ∃ L : Mat, DGauge.Data h p.e p'.e p.k p.s u ∧ L.det ≠ 0 ∧
      ∀ z, DGauge.push h p.s u p.k (c.D.F.lift W) z = d.D.F.lift W' z * L := by
  obtain ⟨u,hu⟩ := DGauge.data_exists hk hs ht
  cases p' with
  | mk e' s' k' hs' he' =>
    dsimp only at hs ht
    subst s' k'
    obtain ⟨L,hL,he⟩ := hu.ordinary hh hd hw hw'
    exact ⟨u,L,hu,hL,he⟩

theorem matrix_J (q : Point) (x : ℝ) :
    Chart.matrix (J q) x = -Chart.matrix q (x+1/2) := by
  change Monodromy.ChartChoice.edge (-q.e) (-q.s) q.k (GaussianEnd.phase x) =
    -Monodromy.ChartChoice.edge q.e q.s q.k (GaussianEnd.phase (↑(x+1/2):ℂ))
  rw [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    RealWinding.phase_half,Monodromy.ChartChoice.edge_neg (-q.e),neg_neg,neg_neg]

theorem push_signed_shift (hh : h ≠ 0) {A : Family} {V : Mat}
    (ho : ∀ x : ℝ, A (↑(x+1) : ℂ) * V = A x*V*(Chart.matrix q (x/h))ᵀ) (x : ℝ) :
    DGauge.push h p.s u p.k A (↑(x+1):ℂ) * V =
    DGauge.push h p.s u p.k A x * V * (Chart.matrix (J q) (x/h))ᵀ := by
  have he : (↑(x+1):ℂ) + h/2 = (↑(x+h/2):ℂ)+1 := by push_cast; ring
  rw [DGauge.push,DGauge.push,he,DGauge.K_one,← Complex.ofReal_one,← Complex.ofReal_add,
    mul_assoc,ho,matrix_J,show (x+h/2)/h = x/h+1/2 by field_simp,
    Complex.ofReal_add x (h/2),Complex.ofReal_div,Complex.ofReal_ofNat]
  simp only [transpose_neg,mul_neg,neg_mul,mul_assoc]

theorem Passage.oriented_D (ha : Passage h p q) (hk : p.k ≠ 0)
    (hb : Passage h (D h p hk) q') (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    q' = J q := by
  obtain ⟨c,W,E,s,t,X₀,hw,std,a⟩ := ha
  obtain ⟨d,W',E',s',t',X₁,hw',_,a'⟩ := hb
  have hs : (D h p hk).s = turn h / p.s := by rw [turn_eq]; rfl
  obtain ⟨u,L,hu,hL,hc⟩ := D_ordinary_ratio hk hs rfl hh hd c d hw hw'
  rw [← normFrame_eq hw] at a
  obtain ⟨Y,T,hy,ho,-⟩ := signed_basis c hw std a
  obtain ⟨α,V,hα,hr,hv,hy'⟩ :=
    signed_normalizer hh.ne' (norm_real c hw) (norm_det c hw) hy a.readout ho
  rw [hy',normFrame_eq hw] at ho
  have hg := DGauge.K_direct hk hu.norm hu.align (0+h/2)
  let B (x : ℝ) := DGauge.push h p.s u p.k (c.D.F.lift W) x * V
  have hb₀ : B 0 = DGauge.K h p.s u p.k (↑(0+h/2):ℂ) * normFrame c W (↑(0+h/2):ℂ) * V := by
    simp [B,DGauge.push,normFrame_eq hw]
  have hV : IsUnit V.det := isUnit_iff_ne_zero.mpr fun h => hv.ne (by rw [h,Complex.zero_re])
  have hr' : IsReal (B 0) := by rw [hb₀]; exact (hg.real.mul (norm_real c hw _)).mul hr
  have hd' : (B 0).det.re < 0 := by
    rw [hb₀,det_mul,det_mul,norm_det c hw,mul_one,Complex.mul_re,hr.det_im,mul_zero,sub_zero]
    exact mul_neg_of_pos_of_neg hg.pos hv
  refine Orientation.param_inj (a'.readout.symm.trans ?_)
  refine negative_readout hh.ne' hw'.lifted_det (origin hw') (B:=B)
    (V:=V⁻¹*L⁻¹) hr' hd' (push_signed_shift (p:=p) (u:=u) hh.ne' (signed_shift hα ho)) ?_
  intro x
  unfold B
  rw [hc,← mul_assoc,mul_assoc _ V,mul_nonsing_inv _ hV,mul_one,mul_assoc,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL),mul_one]

theorem Passage.reciprocal (ha : Passage h p q) (hk : p.k ≠ 0)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    Passage h (D h p hk) (J q) := by
  obtain ⟨c,W,_,_,_,_,hw,-⟩ := id ha
  let p' := D h p hk
  have hs : p'.s = turn h / p.s := by rw [turn_eq]; rfl
  obtain ⟨d⟩ := construct p'.phase_unit p'.surface hh hd
  obtain ⟨V,hv⟩ := D_ordinary hk hs rfl hh hd c d hw
  obtain ⟨E,s,t,X,std⟩ := ChartTransition.ordinary_standard p'.phase_unit p'.surface hh d.N
    (OrdinaryRigidity.framed hv) hv
  obtain ⟨q',ho⟩ := Orientation.ordinary (p:=p') d hh.ne' hv std
  rw [normFrame_eq hv] at ho
  have hb : Passage h (D h p hk) q' := ⟨d,V,E,s,t,X,hv,std,ho⟩
  rwa [← ha.oriented_D hk hb hh hd]

end CriticalAMO.Stability
