module

public import AA_WindowAnchors

/-! # Exponential bounds uniform in the frequency

Each operation adds a fixed amount to the numerator of exp(C/h).
The regularity required here is along every entire parameter curve.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.WindowAnchors
open Matrix RealUpper HalfShift.Chart
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {h C D : ℝ} {S : Set Params} {F G : Params → E} {A B : Params → Mat}

def Hol (S : Set Params) (F : Params → E) : Prop :=
  ∀ γ : ℂ → Params, Differentiable ℂ γ → AnalyticOnNhd ℂ (F ∘ γ) (γ ⁻¹' S)

structure Bound (h C : ℝ) (S : Set Params) (F : Params → E) : Prop where
  pos : 0 < h
  small : h ≤ 1
  nonneg : 0 ≤ C
  hol : Hol S F
  norm : ∀ p ∈ S, ‖F p‖ ≤ Real.exp (C/h)

theorem cost (hh : 0 < h) (hu : h ≤ 1) (hc : 0 ≤ C) : C ≤ Real.exp (C/h) :=
  (le_div_self hc hh hu).trans ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _))

theorem cost_mul (hh : 0 < h) (hu : h ≤ 1) (C D : ℝ) :
    2 * Real.exp (C/h) * Real.exp (D/h) ≤ Real.exp ((C+D+2)/h) := by
  rw [add_div,add_div,Real.exp_add,Real.exp_add,mul_comm (_ * _) (Real.exp (2/h)),
    ← mul_assoc]
  gcongr
  exact cost hh hu (by norm_num)

namespace Bound

theorem of_uniform (hh : 0 < h) (hu : h ≤ 1) (hf : Hol S F)
    (hb : ∀ p ∈ S, ‖F p‖ ≤ C) : Bound h |C| S F :=
  ⟨hh,hu,abs_nonneg _,hf,fun p hp => (hb p hp).trans
    ((le_abs_self C).trans (cost hh hu (abs_nonneg _)))⟩

theorem mono (f : Bound h C S F) (hcd : C ≤ D) : Bound h D S F :=
  ⟨f.pos,f.small,f.nonneg.trans hcd,f.hol,fun p hp => (f.norm p hp).trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hcd f.pos.le))⟩

theorem sum_estimate (f : Bound h C S F) (g : Bound h D S G) (p : Params) (hp : p ∈ S) :
    ‖F p‖ + ‖G p‖ ≤ Real.exp ((C+D+2)/h) := by
  let a := Real.exp (C/h)
  let b := Real.exp (D/h)
  have ha : 1 ≤ a := Real.one_le_exp (div_nonneg f.nonneg f.pos.le)
  have hb : 1 ≤ b := Real.one_le_exp (div_nonneg g.nonneg g.pos.le)
  apply (add_le_add (f.norm p hp) (g.norm p hp)).trans
  apply le_trans _ (cost_mul f.pos f.small C D)
  change a+b ≤ 2*a*b
  nlinarith

theorem add (f : Bound h C S F) (g : Bound h D S G) :
    Bound h (C+D+2) S (fun p => F p + G p) :=
  ⟨f.pos,f.small,by linarith [f.nonneg,g.nonneg],
    fun γ hγ x hx => (f.hol γ hγ x hx).add (g.hol γ hγ x hx),
    fun p hp => (norm_add_le _ _).trans (f.sum_estimate g p hp)⟩

theorem sub (f : Bound h C S F) (g : Bound h D S G) :
    Bound h (C+D+2) S (fun p => F p - G p) :=
  ⟨f.pos,f.small,by linarith [f.nonneg,g.nonneg],
    fun γ hγ x hx => (f.hol γ hγ x hx).sub (g.hol γ hγ x hx),
    fun p hp => (norm_sub_le _ _).trans (f.sum_estimate g p hp)⟩

theorem smul (f : Bound h C S F) (a : ℂ) (hd : ‖a‖ ≤ D) :
    Bound h (C+D) S (fun p => a • F p) := by
  have hn := (norm_nonneg _).trans hd
  refine ⟨f.pos,f.small,add_nonneg f.nonneg hn,
    fun γ hγ x hx => (f.hol γ hγ x hx).const_smul,fun p hp => ?_⟩
  rw [norm_smul,add_div,Real.exp_add,mul_comm ‖a‖]
  exact mul_le_mul (f.norm p hp) (hd.trans (cost f.pos f.small hn)) (norm_nonneg _)
    (Real.exp_pos _).le

theorem mul (a : Bound h C S A) (b : Bound h D S B) :
    Bound h (C+D+2) S (fun p => A p * B p) := by
  refine ⟨a.pos,a.small,by linarith [a.nonneg,b.nonneg],
    fun γ hγ x hx => analytic_matrix_mul (a.hol γ hγ x hx) (b.hol γ hγ x hx),fun p hp => ?_⟩
  exact (AntiDecay.norm_product _ _).trans ((mul_le_mul
    (mul_le_mul_of_nonneg_left (a.norm p hp) (by norm_num)) (b.norm p hp)
    (norm_nonneg _) (by positivity)).trans (cost_mul a.pos a.small C D))

theorem entry (a : Bound h C S A) (i j : Fin 2) :
    Bound h C S (fun p => A p i j) := by
  refine ⟨a.pos,a.small,a.nonneg,?_,fun p hp => (Matrix.norm_apply_le_norm _).trans
    (a.norm p hp)⟩
  intro γ hγ x hx
  exact (analyticAt_pi_iff (f := fun j z => A (γ z) i j)).mp
    ((analyticAt_pi_iff (f := fun i z => A (γ z) i)).mp (a.hol γ hγ x hx) i) j

theorem assemble (hf : ∀ i j, Bound h C S (fun p => A p i j)) : Bound h C S A := by
  have a := hf 0 0
  refine ⟨a.pos,a.small,a.nonneg,?_,fun p hp => (Matrix.norm_le_iff (Real.exp_pos _).le).mpr
    (fun i j => (hf i j).norm p hp)⟩
  intro γ hγ x hx
  exact (analyticAt_pi_iff (f := fun i z => A (γ z) i)).mpr fun i =>
    (analyticAt_pi_iff (f := fun j z => A (γ z) i j)).mpr fun j =>
      (hf i j).hol γ hγ x hx

theorem transpose (a : Bound h C S A) : Bound h C S (fun p => (A p)ᵀ) :=
  assemble (fun i j => a.entry j i)

theorem neg (f : Bound h C S F) : Bound h C S (fun p => -F p) :=
  ⟨f.pos,f.small,f.nonneg,fun γ hγ x hx => (f.hol γ hγ x hx).neg,
    fun p hp => by rw [norm_neg]; exact f.norm p hp⟩

theorem adjugate (a : Bound h C S A) : Bound h C S (fun p => (A p).adjugate) := by
  apply assemble
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  exacts [a.entry 1 1,(a.entry 0 1).neg,(a.entry 1 0).neg,a.entry 0 0]

theorem trace (a : Bound h C S A) :
    Bound h (C+C+2) S (fun p => (A p).trace) := by
  simp only [trace_fin_two]
  exact (a.entry 0 0).add (a.entry 1 1)

end Bound
end CriticalAMO.Monodromy.WindowAnchors
