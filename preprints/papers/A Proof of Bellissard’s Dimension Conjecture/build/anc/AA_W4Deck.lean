module

public import AA_W4Ends

/-! # Full deck reversal on the physical label (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex
open Tangent (Mat)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

def mirror (A : Mat) := RealWinding.flip Aᵀ

theorem mirror_mul (A B : Mat) : mirror (A*B) = mirror A * mirror B := by
  rw [mirror,transpose_mul,flip_mul,mirror,mirror]

theorem mirror_lin {A : Mat} (ha : Direct A) : lin (mirror A) = conj (lin A) := by
  rw [mirror,lin_flip,ha.real.lin_transpose]

theorem mirror_err {A B : Mat} (ha : Direct A) (hb : Direct B) :
    err (mirror A) (mirror B) = conj (err A B) := by
  have he : ratio (mirror A) (mirror B) = conj (ratio A B) := by
    rw [ratio,ratio,← mirror_mul,mirror_lin (ha.mul hb),mirror_lin ha,mirror_lin hb,
      map_div₀,map_mul]
  rw [err,err,he,log_conj]
  exact (arg_lt_pi_iff.mpr (.inl (ratio_pos ha hb).le)).ne

theorem mirror_one : mirror 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirror,flip]

def mirrorLift (X : Lift) := X.transpose.flip

@[simp] theorem mirror_A (X : Lift) : (mirrorLift X).A = mirror X.A := rfl
@[simp] theorem mirror_l (X : Lift) : (mirrorLift X).l = conj X.l := rfl

theorem mirrorLift_one : mirrorLift 1 = 1 := by
  ext1 <;> simp [mirror_one]

theorem mirrorLift_mul (X Y : Lift) : mirrorLift (X*Y) = mirrorLift X * mirrorLift Y := by
  apply Lift.ext
  · simp only [mirror_A,Lift.mul_A,mirror_mul]
  simp only [mirror_l,Lift.mul_l,map_add,mirror_A,mirror_err X.direct Y.direct]

def mirrorLoop (M : Loop) : Loop where
  toFun x := mirrorLift (M x)
  ca := flip_cont.comp M.ca.matrix_transpose
  cl := M.cl.star
  per := fun x => congrArg mirrorLift (M.per x)

theorem mirror_iter (M : Loop) (h : ℝ) (n : ℕ) (x : ℝ) :
    (mirrorLoop M).iter h n x = mirrorLift (M.iter h n x) := by
  induction n with
  | zero => simp [mirrorLift_one]
  | succ n ih => rw [Loop.iter_succ,Loop.iter_succ,ih,mirrorLift_mul]; rfl

theorem mirror_U (M : Loop) (h : ℝ) : (mirrorLoop M).U h = -M.U h := by
  have he (n : ℕ) : (mirrorLoop M).avg h n = -M.avg h n := by
    simp only [Loop.avg,Loop.theta,mirror_iter,mirror_l,conj_im,intervalIntegral.integral_neg]
  apply sub_eq_zero.mp
  apply linear_zero (C:=π)
  intro n
  obtain ⟨a,b⟩ := abs_le.mp (M.approx h n)
  obtain ⟨c,d⟩ := abs_le.mp ((mirrorLoop M).approx h n)
  rw [he] at c d
  exact abs_le.mpr (by constructor <;> linarith)

namespace Chart
open GaussianEnd
open Monodromy (Point)
variable {p q : Point}

theorem deck_matrix (he : q.e = -p.e) (hs : q.s = p.s) (hk : q.k = -p.k) (x : ℝ) :
    matrix q (x+1/2) = -mirror (matrix p x) := by
  rw [matrix_eq,matrix_eq,ofReal_add,ofReal_div,ofReal_one,ofReal_ofNat,
    RealWinding.phase_half,he,hs,hk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [physical,mirror,RealWinding.flip,ConePositive.r] <;> ring

theorem deck_angle (he : q.e = -p.e) (hs : q.s = p.s) (hk : q.k = -p.k)
    (hp : p.s ≠ -1) (x : ℝ) : Rel (loop q (x+1/2)) (mirrorLoop (loop p) x) (-π) := by
  have hm : center q = -conj (center p) := by simp [center,he,hs,hk,ConePositive.r,map_ofNat]; ring
  have hz : I*center q = conj (I*center p) := by simp [hm]
  have hu : arg (I*center p) ≠ π := (mem_slitPlane_iff_arg.mp (center_slit p hp)).1
  have hv : arg (lin (matrix p x) / center p) ≠ π :=
    (arg_lt_pi_iff.mpr (.inl (quotient_pos p x).le)).ne
  refine ⟨.inr (deck_matrix he hs hk x),?_⟩
  change (angle q (x+1/2)).im = (conj (angle p x)).im + -π
  rw [conj_im,angle_im,angle_im,hz,hm,deck_matrix he hs hk,lin_neg,
    mirror_lin (matrix_direct p x),neg_div_neg_eq,← map_div₀,arg_conj,arg_conj,
    ite_eq_right hu,ite_eq_right hv]
  ring

theorem deck_label (he : q.e = -p.e) (hs : q.s = p.s) (hk : q.k = -p.k)
    (hp : p.s ≠ -1) (h : ℝ) : label h q = 1-label h p := by
  have ht (n : ℕ) (x : ℝ) :
      Rel ((loop q).iter h n (x+1/2)) ((mirrorLoop (loop p)).iter h n x) (n*(-π)) := by
    induction n with
    | zero => simpa using Rel.refl 1
    | succ n ih =>
      rw [Loop.iter_succ,Loop.iter_succ,add_right_comm x (1/2),Nat.cast_succ,add_mul,
        one_mul,add_comm _ (-π)]
      exact (deck_angle he hs hk hp _).mul ih
  have hu : (loop q).U h = (mirrorLoop (loop p)).U h + -π := by
    apply Loop.compare_U (α:=1/2) (C:=0)
    intro n x
    rw [Loop.theta,Loop.theta,(ht n x).angle,add_sub_cancel_left,sub_self,abs_zero]
  rw [label,label,hu,mirror_U]
  field_simp
  ring

end Chart
end CriticalAMO.RealWinding

namespace CriticalAMO.Winding
open LabelLattice RealWinding RotationJet Set
open scoped Real ComplexConjugate

def reflectPanel (p : P) : P := (1-p.1,-p.2)

theorem reflectPanel_mem {p : P} (hp : p ∈ cell) : reflectPanel p ∈ cell := by
  refine ⟨?_,by simpa [reflectPanel] using hp.2.1,?_⟩
  · simp only [reflectPanel,mem_Icc]
    constructor <;> linarith [hp.1.1,hp.1.2]
  intro hy
  obtain ⟨ha,hb⟩ := hp.2.2 (neg_eq_zero.mp hy)
  simp only [reflectPanel,mem_Ioo]
  constructor <;> linarith

theorem reflectPanel_phase (h : ℝ) (p : P) : phase h (reflectPanel p) = phase h p := by
  have he : energy (reflectPanel p) = -energy p := by
    have ha : angle (reflectPanel p) = -angle p := by
      simp [angle,reflectPanel,cap]
      ring
    rw [energy,ha,Real.tan_neg,energy]
  simp [phase,untwisted,he,show (reflectPanel p).2 = -p.2 by rfl,coupling_neg,
    Energy.phase,Energy.r,twist]

theorem reflectPanel_physical (h : ℝ) (p : P) :
    physical h (reflectPanel p) = -physical h p := by
  have he : energy (reflectPanel p) = -energy p := by
    have ha : angle (reflectPanel p) = -angle p := by
      simp [angle,reflectPanel,cap]
      ring
    rw [energy,ha,Real.tan_neg,energy]
  simp [physical,reflectPanel_phase,he,show (reflectPanel p).2 = -p.2 by rfl,coupling_neg]
  split <;> ring

theorem cellLabel_reflect {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) {p : P} (hp : p ∈ panel) :
    cellLabel h (reflectPanel p) = 1-cellLabel h p := by
  by_cases hc : p ∈ cell
  · rw [cellLabel_eq h hc,cellLabel_eq h (reflectPanel_mem hc)]
    exact Chart.deck_label (q:=point h _ (reflectPanel_mem hc)) (p:=point h _ hc)
      (reflectPanel_physical _ _) (reflectPanel_phase _ _) (coupling_neg _) (phase_ne_neg_one hh hc) h
  obtain ⟨hy,hx|hx⟩ := missing hp hc <;> simp [cellLabel,cell,reflectPanel,hx,hy]

theorem panel_translate (p : P) : ∃ j : Z, p + embed j ∈ panel := by
  obtain ⟨i,hi,-⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0:ℝ)<1) p.1 0
  obtain ⟨j,hj,-⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0:ℝ)<1) p.2 (-(1/2:ℝ))
  rw [zsmul_eq_mul,mul_one,zero_add] at hi
  rw [zsmul_eq_mul,mul_one,show -(1/2:ℝ)+1 = 1/2 by norm_num] at hj
  exact ⟨(i,j),Ico_subset_Icc_self hi,Ico_subset_Icc_self hj⟩

theorem label_odd {L : P → ℝ} {h : ℝ} (hh : h ∈ Ico (0:ℝ) 1) (hL : Shift L h)
    (he : ∀ p ∈ panel, L p = cellLabel h p) (p : P) : L (-p) = -L p := by
  obtain ⟨j,hj⟩ := panel_translate p
  have hr : reflectPanel (p + embed j) ∈ panel := by
    simp only [panel,reflectPanel,mem_prod,mem_Icc]
    obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := hj
    constructor <;> constructor <;> linarith
  have hv := cellLabel_reflect hh hj
  rw [← he _ hr,← he _ hj] at hv
  have ht : reflectPanel (p + embed j) = -p + embed (1-j.1,-j.2) := by
    ext <;> simp [reflectPanel,embed] <;> ring
  rw [ht,hL,hL] at hv
  simp [weight] at hv
  linarith

end CriticalAMO.Winding
