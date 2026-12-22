module

public import AA_OrientationHalf

/-! # The oriented U47 on ordinary/ordinary overlaps -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding RealUpper SmoothCylinder Recip
open Monodromy (Point Construction)
open Monodromy.ChartChoice (edge_neg relative_signed_germ)
open Tangent (Mat)
open Complex (I)
open Winding.Decode (J)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {p q q' : Point} {h E E' : ℝ} {s t s' t' : ℂ}
  {W W' : ℂ → Mat} {X₀ X₁ : Mat}

theorem back_factor
    (c : Construction h p.e p.s p.k)
    (d : Construction h (J p).e (J p).s (J p).k)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hw : d.IsOrdinary W')
    (std : ChartTransition.Standard c.D.F W E s t X₀) :
    s*t ≠ 0 ∧ ∃ K : Mat, ∀ x : ℝ, normFrame d W' x =
      ChartTransition.inBasis c.D.F W X₀ (↑(x+1/2) : ℂ) *
        ChartTransition.L t (turn ((x+1/2)/h)) * K := by
  have he : ∀ ξ, Monodromy.ChartChoice.edge p.e p.s p.k ξ * (1:Mat) =
      -(1 * Monodromy.ChartChoice.edge (J p).e (J p).s (J p).k (-ξ)) :=
    fun ξ => by rw [mul_one,one_mul]; exact edge_neg _ _ _ _
  have h₀ : (1:Mat).det ≠ 0 := by simp
  obtain ⟨R,hR,hdiag,hg⟩ := relative_signed_germ c d hd h₀ he
  have ha : Monodromy.ChartChoice.Signed c d 1 R :=
    ⟨h₀,by ext i j; fin_cases i <;> fin_cases j <;> simp,he,hR,hdiag,hg⟩
  have hb := ha.back_complement hh hw
  obtain ⟨K,hK⟩ := std.half_factor hh.ne' hb
  refine ⟨std.parameter_ne hh.ne' hb,K * (d.D.F.lift W' 0)⁻¹,fun x => ?_⟩
  have hz : (↑(x+1/2) : ℂ)-1/2 = x := by push_cast; ring
  have hh' := hK (↑(x+1/2) : ℂ)
  rw [Monodromy.ChartChoice.back,one_mul,hz,half_turn] at hh'
  rw [normFrame,hh',mul_assoc]

theorem signed_factor {α : ℂ} {V K T R : Mat} {A B : ℂ → Mat}
    (hB : ∀ x : ℝ, B x =
      A (↑(x+1/2) : ℂ) * (α • (V * (base q.k)ᵀ)) *
        ChartTransition.L (I*q.k) (turn ((x+1/2)/h)) * K * T)
    {u : ℂ} (hg : ∀ x : ℝ, (base q.k)ᵀ * ChartTransition.L (I*q.k) (turn x) =
      (gauge q.k (path u x))ᵀ * R) :
    ∃ N : Mat, ∀ x : ℝ, B x = twisted h q.k u (fun y => A y*V) x * N := by
  refine ⟨α • (R*K*T),fun x => ?_⟩
  rw [hB,twisted]
  simp only [mul_smul_comm,smul_mul_assoc]
  rw [← mul_assoc _ V,mul_assoc _ (base q.k)ᵀ,hg]
  simp only [mul_assoc]

theorem oriented_J
    (c : Construction h p.e p.s p.k)
    (d : Construction h (J p).e (J p).s (J p).k)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hw : c.IsOrdinary W) (hw' : d.IsOrdinary W')
    (std : ChartTransition.Standard c.D.F W E s t X₀)
    (a : Oriented h (normFrame c W) p q s t E)
    (a' : Oriented h (normFrame d W') (J p) q' s' t' E') :
    ∃ hk : q.k ≠ 0, q' = Winding.Decode.D h⁻¹ q hk := by
  obtain ⟨hst,K,hK⟩ := back_factor c d hh hd hw' std
  have hk : q.k ≠ 0 := by
    intro hq
    apply hst
    rw [← a.parameter,hq]
    simp
  refine ⟨hk,param_inj (a'.readout.symm.trans ?_)⟩
  obtain ⟨Y,T,hy,ho,ht⟩ := signed_basis c hw std a
  obtain ⟨α,V,hα,hr,hv,hy'⟩ :=
    signed_normalizer hh.ne' (norm_real c hw) (norm_det c hw) hy a.readout ho
  rw [hy'] at ho ht
  obtain ⟨u,hu,hw₀⟩ := choose_phase hk q.phase_unit (turn_unit h⁻¹)
  obtain ⟨R,hR⟩ := gauge_factor hk q.phase_unit (turn_unit h⁻¹) hu hw₀
  obtain ⟨N,hN⟩ := signed_factor (A:=normFrame c W) (B:=normFrame d W') (h:=h)
    (q:=q) (α:=α) (V:=V) (K:=T) (T:=K) (fun x => by rw [hK,ht]) hR
  have hg : Direct (gauge q.k (path u ((0+1/2)/h)))ᵀ :=
    (gauge_direct hk (path_unit hu _)).transpose
  refine negative_readout hh.ne' (norm_det d hw') (base_zero d hw') ?_ ?_ ?_ hN
  · exact ((norm_real c hw _).mul hr).mul hg.real
  · rw [twisted,det_mul,det_mul,norm_det c hw,one_mul,Complex.mul_re,hr.det_im,
      zero_mul,sub_zero]
    exact mul_neg_of_neg_of_pos hv hg.pos
  · have hs : (Winding.Decode.D h⁻¹ q hk).s = turn h⁻¹/q.s := by
      simp [Winding.Decode.D,Winding.Decode.fromPhase,RotationJet.Angle.phase,turn,Circle.coe_exp]
    exact twisted_shift hk hs rfl hw₀ (signed_shift hα ho)

theorem D_succ (h : ℝ) (q : Point) (hk : q.k ≠ 0) :
    Winding.Decode.D (h+1) q hk = J (Winding.Decode.D h q hk) := by
  have hp (y : ℝ) : RotationJet.Angle.phase (π*y) = turn y := by
    simp [RotationJet.Angle.phase,Circle.coe_exp,turn]
  have ht : (Winding.Decode.D (h+1) q hk).s = -(Winding.Decode.D h q hk).s := by
    change RotationJet.Angle.phase (π*(h+1))/q.s = -(RotationJet.Angle.phase (π*h)/q.s)
    rw [hp,hp,turn_one,neg_div]
  refine Winding.Decode.eq_of_fields ?_ ht rfl
  simp [J,Winding.Decode.D,Winding.Decode.fromPhase,hp,turn_one,neg_div]

open PlaneWind LabelLattice in
theorem D_digit (h : ℝ) (q : Point) (hk : q.k ≠ 0) (n : ℕ) :
    same (Winding.Decode.pos h (Winding.Decode.D (h+n) q hk))
      (Winding.Decode.pos h q + embed (n,1)) := by
  induction n with
  | zero => simpa using Winding.Decode.D_pos h hk
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,D_succ]
    obtain ⟨i,hi⟩ := Winding.Decode.J_pos h (Winding.Decode.D (h+n) q hk)
    obtain ⟨j,hj⟩ := ih
    refine ⟨i+j,?_⟩
    rw [hi,hj]
    ext <;> simp [embed,evenGrid] <;> ring

open PlaneWind LabelLattice in
theorem D_tail (h : ℝ) (q : Point) (hk : q.k ≠ 0) :
    same (Winding.Decode.pos (Gauss.step h) (Winding.Decode.D h⁻¹ q hk))
      (Winding.Decode.pos (Gauss.step h) q + embed (Gauss.digit h,1)) := by
  simpa only [Gauss.step,sub_add_cancel] using D_digit (Gauss.step h) q hk (Gauss.digit h)

end CriticalAMO.Orientation
