module

public import AA_W4Matrix

/-! # An explicit periodic lift on the finite chart (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Chart
open Matrix Complex ConePositive
open Tangent (Mat)
open Monodromy (Point)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

def angle (p : Point) (x : ℝ) : ℂ :=
  log (I*center p) + log (lin (matrix p x)/center p) + log (-I)

theorem angle_exp (p : Point) (x : ℝ) : exp (angle p x) = lin (matrix p x) := by
  have hc := center_ne p
  rw [angle,exp_add,exp_add,exp_log (mul_ne_zero I_ne_zero hc),
    exp_log (div_ne_zero (matrix_direct p x).ne hc),exp_log (neg_ne_zero.mpr I_ne_zero),
    mul_assoc I,mul_div_cancel₀ _ hc]
  linear_combination -(lin (matrix p x)) * Complex.I_sq

theorem angle_im (p : Point) (x : ℝ) :
    (angle p x).im = arg (I*center p) + arg (lin (matrix p x)/center p) - π/2 := by
  simp [angle,log_im,sub_eq_add_neg]

theorem angle_bound (p : Point) (x : ℝ) : |(angle p x).im| ≤ 2*π := by
  rw [angle_im]
  have hu := abs_le.mp (abs_arg_le_pi (I*center p))
  have hv := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (quotient_pos p x)))
  apply abs_le.mpr
  constructor <;> linarith [Real.pi_pos]

section family

variable {X : Type*} [TopologicalSpace X] {p : X → Point} {x : X → ℝ}

theorem matrix_cont (ce : Continuous (fun z => (p z).e)) (cs : Continuous (fun z => (p z).s))
    (ck : Continuous (fun z => (p z).k)) (cx : Continuous x) :
    Continuous (fun z => matrix (p z) (x z)) := by
  have hr : Continuous (fun z => r (p z).k) := by unfold r; fun_prop
  have hp : Continuous (fun z => GaussianEnd.phase (x z)) := by unfold GaussianEnd.phase; fun_prop
  have hn (z : X) : (2:ℂ)*r (p z).k ≠ 0 :=
    mul_ne_zero two_ne_zero (by exact_mod_cast (r_pos _).ne')
  simp only [matrix_eq]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [physical] <;> fun_prop (disch:= exact hn _)

theorem center_cont (ce : Continuous (fun z => (p z).e))
    (cs : Continuous (fun z => (p z).s)) (ck : Continuous (fun z => (p z).k)) :
    Continuous (fun z => center (p z)) := by
  unfold center r
  fun_prop

theorem angle_cont (ce : Continuous (fun z => (p z).e)) (cs : Continuous (fun z => (p z).s))
    (ck : Continuous (fun z => (p z).k)) (cx : Continuous x)
    (hs : ∀ z, (p z).s ≠ -1) : Continuous (fun z => angle (p z) (x z)) := by
  have ha := center_cont ce cs ck
  have hb := lin_cont.comp (matrix_cont ce cs ck cx)
  have hc := hb.div ha (fun z => center_ne (p z))
  exact (((continuous_const.mul ha).clog (fun z => center_slit (p z) (hs z))).add
    (hc.clog (fun z => mem_slitPlane_iff.mpr (.inl (quotient_pos (p z) (x z)))))).add
    continuous_const

end family

theorem matrix_per (p : Point) (x : ℝ) : matrix p (x+1) = matrix p x := by
  rw [matrix,ofReal_add,ofReal_one,RealUpper.periodic,matrix]

def loop (p : Point) : Loop where
  toFun x := ⟨matrix p x,matrix_direct p x,angle p x,angle_exp p x⟩
  ca := matrix_cont (p:=fun _ => p) continuous_const continuous_const continuous_const continuous_id
  cl := by
    have hc := matrix_cont (p:=fun _ => p) continuous_const continuous_const continuous_const
      (continuous_id (X:=ℝ))
    exact (continuous_const.add (((lin_cont.comp hc).div_const (center p)).clog
      fun x => mem_slitPlane_iff.mpr (.inl (quotient_pos p x)))).add continuous_const
  per := by
    intro x
    apply Lift.ext
    · exact matrix_per p x
    change angle p (x+1) = angle p x
    rw [angle,matrix_per,angle]

@[simp] theorem loop_A (p : Point) (x : ℝ) : (loop p x).A = matrix p x := rfl
@[simp] theorem loop_l (p : Point) (x : ℝ) : (loop p x).l = angle p x := rfl

def label (h : ℝ) (p : Point) := -(loop p).U h / π

theorem angle_pos (p : Point) (x : ℝ) (hs : 0 < p.s.re) (ht : 0 < (lin (matrix p x)).re) :
    ((loop p x).l).im ∈ Set.Ioc (-(π/2)) 0 := by
  have h₁ : 0 < (I*center p).re := by
    simp [center,mul_re,mul_im,mul_pos (r_pos _) hs]
  have h₂ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl h₁))
  have h₃ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl (quotient_pos p x)))
  have h₄ := Complex.arg_mul (mul_ne_zero I_ne_zero (center_ne p))
    (div_ne_zero (matrix_direct p x).ne (center_ne p)) (by constructor <;> linarith)
  rw [mul_assoc,mul_div_cancel₀ _ (center_ne p)] at h₄
  have h₅ : 0 < (I*lin (matrix p x)).re := by simpa [lin_eq] using h₁
  have h₆ : 0 < (I*lin (matrix p x)).im := by simpa using ht
  have h₇ : 0 < arg (I*lin (matrix p x)) :=
    (arg_nonneg_iff.mpr h₆.le).lt_of_ne fun e => h₆.ne' (arg_eq_zero_iff.mp e.symm).2
  have h₈ := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (.inl h₅))
  rw [loop_l,angle_im,← h₄]
  constructor <;> linarith

set_option maxHeartbeats 600000 in
theorem label_cont {X : Type*} [TopologicalSpace X] {p : X → Point} {h : X → ℝ}
    (ce : Continuous (fun z => (p z).e)) (cs : Continuous (fun z => (p z).s))
    (ck : Continuous (fun z => (p z).k)) (ch : Continuous h)
    (hs : ∀ z, (p z).s ≠ -1) : Continuous (fun z => label (h z) (p z)) := by
  refine Continuous.div_const (Continuous.neg (Loop.continuous_U (P:=fun z => loop (p z)) ch ?_ ?_)) _
  · exact matrix_cont (X:=X × ℝ) (p:=fun z => p z.1) (x:=Prod.snd) (ce.comp continuous_fst) (cs.comp continuous_fst)
      (ck.comp continuous_fst) continuous_snd
  exact angle_cont (X:=X × ℝ) (p:=fun z => p z.1) (x:=Prod.snd) (ce.comp continuous_fst) (cs.comp continuous_fst)
    (ck.comp continuous_fst) continuous_snd (fun z => hs z.1)

theorem label_bound (h : ℝ) (p : Point) : |label h p| ≤ 5/2 := by
  have ht : ∀ x ∈ Set.uIoc (0:ℝ) 1, ‖(loop p).theta h 1 x‖ ≤ 2*π := by
    intro x _
    simpa [Loop.theta,Loop.iter_succ] using angle_bound p x
  have hu : |(loop p).avg h 1| ≤ 2*π := by
    simpa [Loop.avg] using intervalIntegral.norm_integral_le_of_norm_le_const ht
  have hv := (loop p).approx h 1
  rw [Nat.cast_one,one_mul] at hv
  rw [label,abs_div,abs_neg,abs_of_pos Real.pi_pos,div_le_iff₀ Real.pi_pos]
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hu,abs_le.mp hv]

end CriticalAMO.RealWinding.Chart
