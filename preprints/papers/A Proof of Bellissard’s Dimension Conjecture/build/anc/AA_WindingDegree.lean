module

public import AA_WindingScale

/-! # Phase-dependent projective conjugacy of arbitrary integral degree (W3) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex Winding intervalIntegral
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {h α D C : ℝ} {j : ℤ} {P : ℝ → Lift}

theorem linear_zero {a : ℝ} (h : ∀ n : ℕ, |n*a| ≤ C) : a = 0 := by
  by_contra ha
  obtain ⟨n,hn⟩ := exists_nat_gt (C/|a|)
  have hh := h n
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hh
  exact (not_lt.mpr hh) ((div_lt_iff₀ (abs_pos.mpr ha)).mp hn)

theorem Loop.compare_U (M N : Loop)
    (hc : ∀ (n : ℕ) x, |N.theta h n (x+α) - M.theta h n x - n*D| ≤ C) :
    N.U h = M.U h + D := by
  apply sub_eq_zero.mp
  apply linear_zero (C:=C+π)
  intro n
  have ht : ∀ x ∈ Set.uIoc (0:ℝ) 1,
      ‖N.theta h n (x+α) - M.theta h n x - n*D‖ ≤ C := by
    intro x _
    rw [Real.norm_eq_abs]
    exact hc n x
  have hu := norm_integral_le_of_norm_le_const ht
  have cn : Continuous (fun x => N.theta h n (x+α)) :=
    (N.theta_cont h n).comp (continuous_id.add continuous_const)
  have cm := M.theta_cont h n
  have cs : Continuous (fun x => N.theta h n (x+α) - M.theta h n x) := cn.sub cm
  rw [integral_sub (cs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_sub (cn.intervalIntegrable _ _) (cm.intervalIntegrable _ _),
    N.shifted_avg,integral_const,sub_zero,one_smul,Real.norm_eq_abs] at hu
  have hv : |N.avg h n - M.avg h n - n*D| ≤ C := by simpa [avg] using hu
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  obtain ⟨h₃,h₄⟩ := abs_le.mp (M.approx h n)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (N.approx h n)
  apply abs_le.mpr
  constructor <;> linarith

theorem conjugate_iter (M N : Loop)
    (hc : ∀ x, Rel (N (x+α) * P x) (P (x+h) * M x) D)
    (n : ℕ) (x : ℝ) :
    Rel (N.iter h n (x+α) * P x) (P (x+n*h) * M.iter h n x) (n*D) := by
  induction n with
  | zero => simpa using Rel.refl (P x)
  | succ n ih =>
    have ht := ((Rel.refl (N (x+n*h+α))).mul ih)
    rw [← mul_assoc _ (P _) (M.iter _ _ _)] at ht
    have hh := ht.trans ((hc (x+n*h)).mul (Rel.refl _))
    rw [Loop.iter_succ,Loop.iter_succ,Nat.cast_succ,add_mul,one_mul,← add_assoc,add_right_comm x α]
    rw [zero_add,add_zero,mul_assoc (P _),← mul_assoc (N _)] at hh
    rwa [add_mul,one_mul]

theorem degree (M N : Loop) {B : ℝ → Mat} {b : ℝ → ℂ}
    (cb : Continuous B) (hb : ∀ x, Direct (B x))
    (cl : Continuous b) (he : ∀ x, exp (b x) = lin (B x))
    (hw : ∀ x, (b (x+1)).im = (b x).im + j*π)
    (hc : ∀ x, Signed ((N (x+α)).A * B x) (B (x+h) * (M x).A)) :
    ∃ a : ℤ, N.U h = M.U h + j*π*h + a*π := by
  let P (x : ℝ) : Lift := ⟨B x,hb x,b x,he x⟩
  have ca : Continuous (fun x => (N (x+α) * P x).l) := by
    have cf : Continuous (fun x => x+α) := by fun_prop
    exact ((N.cl.comp cf).add cl).add
      (err_family (N.ca.comp cf) cb (fun x => (N _).direct) hb)
  have cd : Continuous (fun x => (P (x+h) * M x).l) := by
    have cf : Continuous (fun x => x+h) := by fun_prop
    exact ((cl.comp cf).add M.cl).add
      (err_family (cb.comp cf) M.ca (fun x => hb _) (fun x => (M x).direct))
  obtain ⟨a,ha⟩ := Rel.integral (P:=fun x => N (x+α) * P x) (Q:=fun x => P (x+h) * M x) ca cd hc
  let f := fun x => (b x).im - j*π*x
  have cf : Continuous f := by unfold f; fun_prop
  have hp : Function.Periodic f 1 := by
    intro x
    dsimp [f]
    rw [hw]
    ring
  obtain ⟨C,hC⟩ := (hp.compact_of_continuous one_ne_zero cf).exists_bound_of_continuousOn
    continuousOn_id
  have hh (x : ℝ) : |(P x).l.im - j*π*x| ≤ C := by
    simpa only [id,Real.norm_eq_abs] using hC (f x) (Set.mem_range_self x)
  refine ⟨a,?_⟩
  rw [add_assoc]
  apply M.compare_U N (α:=α) (C:=2*C+π)
  intro n x
  have he' := (conjugate_iter M N ha n x).angle
  obtain ⟨u,v⟩ := abs_le.mp (hh x)
  obtain ⟨w,z⟩ := abs_le.mp (hh (x+n*h))
  obtain ⟨u',v'⟩ := abs_lt.mp (Lift.bound (N.iter h n (x+α)) (P x))
  obtain ⟨w',z'⟩ := abs_lt.mp (Lift.bound (P (x+n*h)) (M.iter h n x))
  unfold Loop.theta
  apply abs_le.mpr
  constructor <;> linarith only [he',u,v,w,z,u',v',w',z']

end CriticalAMO.RealWinding
