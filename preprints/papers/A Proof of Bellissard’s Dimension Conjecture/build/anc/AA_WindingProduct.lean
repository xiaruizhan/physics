module

public import AA_WindingLift
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Products of lifted loops, their continuous dependence and averaged defect -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex MeasureTheory intervalIntegral
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {X : Type*} [TopologicalSpace X]

theorem err_family {A B : X → Mat} (ca : Continuous A) (cb : Continuous B)
    (ha : ∀ x, Direct (A x)) (hb : ∀ x, Direct (B x)) :
    Continuous (fun x => err (A x) (B x)) := by
  have h : Continuous (fun x => ratio (A x) (B x)) :=
    (lin_cont.comp (ca.mul cb)).div ((lin_cont.comp ca).mul (lin_cont.comp cb))
      (fun x => mul_ne_zero (ha x).ne (hb x).ne)
  exact h.clog fun x => mem_slitPlane_iff.mpr (.inl (ratio_pos (ha x) (hb x)))

namespace Loop

def iter (M : Loop) (h : ℝ) : ℕ → ℝ → Lift
  | 0, _ => 1
  | n+1, x => M (x+n*h) * iter M h n x

variable (M : Loop) (h : ℝ)

@[simp] theorem iter_zero (x : ℝ) : M.iter h 0 x = 1 := rfl
theorem iter_succ (n : ℕ) (x : ℝ) :
    M.iter h (n+1) x = M (x+n*h) * M.iter h n x := rfl

theorem iter_add (m n : ℕ) (x : ℝ) :
    M.iter h (m+n) x = M.iter h n (x+m*h) * M.iter h m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,iter_succ,ih,iter_succ,mul_assoc,Nat.cast_add,add_mul,add_assoc]

theorem periodic_iter (n : ℕ) : Function.Periodic (M.iter h n) 1 := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [iter_succ,iter_succ,ih,add_right_comm x 1,M.per]

theorem family {P : X → Loop} {d f : X → ℝ} (cd : Continuous d) (cf : Continuous f)
    (ca : Continuous (fun x : X × ℝ => (P x.1 x.2).A))
    (cl : Continuous (fun x : X × ℝ => (P x.1 x.2).l)) (n : ℕ) :
    Continuous (fun x => ((P x).iter (d x) n (f x)).A) ∧
    Continuous (fun x => ((P x).iter (d x) n (f x)).l) := by
  induction n with
  | zero => exact ⟨continuous_const,continuous_const⟩
  | succ n ih =>
    have cg : Continuous (fun x => (x,f x+n*d x)) := by fun_prop
    have ha := ca.comp cg
    have hl := cl.comp cg
    exact ⟨ha.mul ih.1,(hl.add ih.2).add (err_family ha ih.1 (fun x => (P x _).direct)
      (fun x => ((P x).iter (d x) n (f x)).direct))⟩

def theta (n : ℕ) (x : ℝ) := (M.iter h n x).l.im

theorem theta_cont (n : ℕ) : Continuous (M.theta h n) :=
  (family (P:=fun _ : ℝ => M) (d:=fun _ => h) (f:=id) continuous_const continuous_id
    (M.ca.comp continuous_snd) (M.cl.comp continuous_snd) n).2.im

theorem theta_per (n : ℕ) : Function.Periodic (M.theta h n) 1 := by
  intro x
  rw [theta,theta,M.periodic_iter h n x]

def avg (n : ℕ) := ∫ x in (0:ℝ)..1, M.theta h n x

@[simp] theorem avg_zero : M.avg h 0 = 0 := by simp [avg,theta]

theorem avg_cont {P : X → Loop} {d : X → ℝ} (cd : Continuous d)
    (ca : Continuous (fun x : X × ℝ => (P x.1 x.2).A))
    (cl : Continuous (fun x : X × ℝ => (P x.1 x.2).l)) (n : ℕ) :
    Continuous (fun x => (P x).avg (d x) n) := by
  have h₁ : Continuous (fun x : (X × ℝ) × ℝ => (P x.1.1 x.2).A) :=
    ca.comp (continuous_fst.fst.prodMk continuous_snd)
  have h₂ : Continuous (fun x : (X × ℝ) × ℝ => (P x.1.1 x.2).l) :=
    cl.comp (continuous_fst.fst.prodMk continuous_snd)
  exact continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => (P x).theta (d x) n y)
    (family (P:=fun x : X × ℝ => P x.1) (cd.comp continuous_fst)
      continuous_snd h₁ h₂ n).2.im _ _

theorem defect (m n : ℕ) :
    |M.avg h (m+n) - M.avg h n - M.avg h m| ≤ π/2 := by
  have hc : Continuous (fun x : ℝ => M.theta h n (x+m*h)) :=
    (M.theta_cont h n).comp (continuous_id.add continuous_const)
  have hs : (∫ x in (0:ℝ)..1,M.theta h n (x+m*h)) = M.avg h n := by
    rw [avg,integral_comp_add_right,zero_add,add_comm 1,
      (M.theta_per h n).intervalIntegral_add_eq _ 0,zero_add]
  have hc' : Continuous (fun x => M.theta h (m+n) x - M.theta h n (x+m*h)) :=
    (M.theta_cont h _).sub hc
  rw [← hs,avg,avg,← integral_sub ((M.theta_cont h _).intervalIntegrable _ _)
    (hc.intervalIntegrable _ _),← integral_sub
      (hc'.intervalIntegrable _ _) ((M.theta_cont h _).intervalIntegrable _ _)]
  have ht : ∀ x ∈ Set.uIoc (0:ℝ) 1,
      ‖M.theta h (m+n) x - M.theta h n (x+m*h) - M.theta h m x‖ ≤ π/2 := by
    intro x _
    rw [Real.norm_eq_abs,theta,theta,theta,iter_add]
    exact (Lift.bound _ _).le
  simpa using norm_integral_le_of_norm_le_const ht

end Loop
end CriticalAMO.RealWinding
