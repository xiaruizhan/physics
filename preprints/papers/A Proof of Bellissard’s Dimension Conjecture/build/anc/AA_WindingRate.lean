module

public import AA_WindingSign
public import AA_WindingAverage

/-! # From a signed matrix recurrence to a translation rate -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex Winding intervalIntegral
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {d T h α r : ℝ} {B : ℝ → Lift}

namespace Loop
variable (M : Loop)

theorem iter_fract (h : ℝ) (n : ℕ) (x : ℝ) :
    M.iter (Int.fract h) n x = M.iter h n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter_succ,iter_succ,ih]
    have ht : x + n*Int.fract h = x+n*h - (((n:ℤ)*⌊h⌋ : ℤ):ℝ)*1 := by
      rw [Int.fract]
      push_cast
      ring
    rw [ht,M.per.sub_int_mul_eq]

theorem U_fract (h : ℝ) : M.U (Int.fract h) = M.U h := by
  apply tendsto_nhds_unique (M.limit (Int.fract h))
  simpa only [avg,theta,iter_fract] using M.limit h

theorem shifted_avg (h α : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..1,M.theta h n (x+α)) = M.avg h n :=
  periodic_average (M.theta_per h n) α

theorem left_iter (hh : ∀ x, Rel (B (x+d)) (M (x/T+α) * B x) r)
    (n : ℕ) (x : ℝ) :
    Rel (B (x+n*d)) (M.iter (d/T) n (x/T+α) * B x) (n*r) := by
  induction n with
  | zero => simpa using Rel.refl (B x)
  | succ n ih =>
    have ht := (hh (x+n*d)).trans ((Rel.refl _).mul ih)
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,iter_succ,mul_assoc]
    rw [add_div,mul_div_assoc,add_right_comm (x/T),zero_add,add_comm r] at ht
    rwa [add_mul,one_mul]

theorem left_mean (ca : Continuous (fun x => (B x).A)) (cl : Continuous (fun x => (B x).l))
    (hh : ∀ x, Signed (B (x+d)).A ((M (x/T+α)).A * (B x).A)) :
    ∃ a : ℤ, MeanStep (fun x => (B x).l.im) d T (M.U (d/T) + a*π) := by
  have cf : Continuous (fun x => x/T+α) := by fun_prop
  have cp : Continuous (fun x => (B (x+d)).l) := cl.comp (continuous_id.add continuous_const)
  have cq : Continuous (fun x => (M (x/T+α) * B x).l) :=
    ((M.cl.comp cf).add cl).add (err_family (M.ca.comp cf) ca (fun x => (M _).direct)
      (fun x => (B x).direct))
  obtain ⟨a,ha⟩ := Rel.integral (P:=fun x => B (x+d)) (Q:=fun x => M (x/T+α) * B x) cp cq hh
  let θ := M.theta (d/T)
  refine ⟨a,π/2,fun n => ⟨fun x => θ n (x+α)+n*(a*π),?_,?_,?_,?_⟩⟩
  · exact ((M.theta_cont _ n).comp (continuous_id.add continuous_const)).add continuous_const
  · intro x
    dsimp only
    rw [add_right_comm x 1]
    unfold θ
    rw [M.theta_per _ _ _]
  · intro x
    dsimp only
    have ih := (M.left_iter ha n x).angle
    rw [ih]
    unfold θ theta
    convert (Lift.bound (M.iter (d/T) n (x/T+α)) (B x)).le using 2
    ring
  · have ct : Continuous (fun x => θ n (x+α)) :=
      (M.theta_cont _ _).comp (continuous_id.add continuous_const)
    rw [integral_add (ct.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_const,sub_zero,one_smul]
    unfold θ
    rw [M.shifted_avg]
    convert M.approx (d/T) n using 2
    ring

end Loop
end CriticalAMO.RealWinding
