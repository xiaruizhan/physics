module

public import AA_W4Seam
public import AA_PhaseTransfer

/-! # The true signed horizontal identification (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Chart
open Complex GaussianEnd ConePositive
open Monodromy (Point)
open scoped Real ComplexConjugate

variable {p q : Point}

theorem opposite (he : q.e = -p.e) (hs : q.s = -p.s) (hk : q.k = p.k) (x : ℝ) :
    matrix q (x+1/2) = -matrix p x := by
  rw [matrix_eq,matrix_eq,ofReal_add,ofReal_div,ofReal_one,ofReal_ofNat,
    RealWinding.phase_half,he,hs,hk]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [physical] <;> ring

theorem opposite_angle (he : q.e = -p.e) (hs : q.s = -p.s) (hk : q.k = p.k)
    (hp : 0 < p.e) (x : ℝ) : Rel (loop q (x+1/2)) (loop p x) (-π) := by
  have hm : center q = -center p := by simp [center,he,hs,hk]; ring
  have hh : 0 < (I*center p).im := by simp [center,hp]
  refine ⟨.inr (opposite he hs hk x),?_⟩
  rw [loop_l,loop_l,angle_im,angle_im,opposite he hs hk,hm,lin_neg,
    neg_div_neg_eq,mul_neg,arg_neg_eq_arg_sub_pi_of_im_pos hh]
  ring

theorem opposite_label (he : q.e = -p.e) (hs : q.s = -p.s) (hk : q.k = p.k)
    (hp : 0 < p.e) (h : ℝ) : label h q = label h p + 1 := by
  have ht (n : ℕ) (x : ℝ) :
      Rel ((loop q).iter h n (x+1/2)) ((loop p).iter h n x) (n*(-π)) := by
    induction n with
    | zero => simpa using Rel.refl 1
    | succ n ih =>
      rw [Loop.iter_succ,Loop.iter_succ,add_right_comm x (1/2),Nat.cast_succ,add_mul,
        one_mul,add_comm _ (-π)]
      exact (opposite_angle he hs hk hp _).mul ih
  have hu : (loop q).U h = (loop p).U h + -π := by
    apply Loop.compare_U (α:=1/2) (C:=0)
    intro n x
    rw [Loop.theta,Loop.theta,(ht n x).angle,add_sub_cancel_left,sub_self,abs_zero]
  rw [label,label,hu]
  field_simp
  ring

def opp (p : Point) : Point :=
  ⟨-p.e,-p.s,p.k,by rw [norm_neg,p.phase_unit],by
    simpa [RealUpper.Surface] using p.surface⟩

theorem opp_label (hp : p.e < 0) (h : ℝ) : label h p = label h (opp p) + 1 := by
  exact opposite_label (p:=opp p) (q:=p) (by simp [opp]) (by simp [opp]) rfl (neg_pos.mpr hp) h

end CriticalAMO.RealWinding.Chart

namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet RealWinding
open scoped ComplexConjugate

theorem side_positive {h y : ℝ} (hh : h ∈ Ico (0:ℝ) 1) (hy : |y| ≤ 1/2)
    (hk : coupling y ≠ 0) : 0 < physical h (0,y) := by
  have hu (x : ℝ) : phase 0 (x,y) = untwisted (x,y) := by
    simp [phase,twist,Angle.phase]
  have ha := (side (h:=0) hk).1
  rw [hu,hu] at ha
  have hr : (untwisted (0,y)).re = 0 := by
    have hpos (x : ℝ) : 0 ≤ (untwisted (x,y)).re := by simp [untwisted,Energy.phase]
    have h1 := hpos 1
    rw [ha,Complex.neg_re] at h1
    exact le_antisymm (neg_nonneg.mp h1) (hpos 0)
  have ht := twist_range hh hy
  have hc : 0 < (Angle.phase (twist h y)).re := by
    unfold Angle.phase
    rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero]
    exact cos_pos_of_mem_Ioo ⟨(neg_lt_zero.mpr pi_div_two_pos).trans_le ht.1,ht.2⟩
  have hb : 0 < energy (0,y) := by
    simp only [energy,angle,mul_zero,sub_zero,one_mul,cap_formula hk,tan_arctan]
    have := abs_pos.mpr hk
    positivity
  have he : physical h (0,y) = energy (0,y) * (Angle.phase (twist h y)).re := by
    rw [physical]
    dsimp only
    rw [ite_eq_right hk,phase,Complex.mul_im,hr,zero_mul,zero_add]
    simp only [untwisted,Energy.phase,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,
      Complex.ofReal_re,zero_add]
    unfold Energy.r
    field_simp
  rw [he]
  exact mul_pos hb hc

theorem cellLabel_side : ∀ h ∈ Ico (0:ℝ) 1, ∀ y ∈ Icc (-(1/2:ℝ)) (1/2),
    cellLabel h (1,y) = cellLabel h (0,y) + 1 := by
  intro h hh y hy
  by_cases hz : y = 0
  · subst y
    simp [cellLabel,cell]
  have hk := mt (coupling_zero_iff (abs_le.mpr hy)).mp hz
  have hl : ((0:ℝ),y) ∈ cell := ⟨by norm_num,abs_le.mpr hy,fun h => (hz h).elim⟩
  have hr : ((1:ℝ),y) ∈ cell := ⟨by norm_num,abs_le.mpr hy,fun h => (hz h).elim⟩
  rw [cellLabel_eq _ hl,cellLabel_eq _ hr]
  exact Chart.opposite_label (p:=point h _ hl) (q:=point h _ hr)
    (side hk).2 (side hk).1 rfl (side_positive hh (abs_le.mpr hy) hk) h

end CriticalAMO.Winding
