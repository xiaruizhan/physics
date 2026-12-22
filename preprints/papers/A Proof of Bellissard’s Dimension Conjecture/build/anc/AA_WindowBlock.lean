module

public import AA_WindowBounds

/-! # Uniform control of the finite input product in R8 -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.WindowAnchors
open Matrix SmoothCylinder GaussianEnd RealUpper HalfShift.Chart
open Tangent (Mat c0 p0 q0)
open CriticalAMO.Frame (transfer)
open AntiDecay (point original relativeInput)
open ChartTransition (Standard inBasis)
open scoped Topology Matrix.Norms.Elementwise Real

variable {h M L E E' : ℝ} {z s t : ℂ} {S : Set Params} {n : ℕ}

def kernel (x : Params) (u v : ℂ) :=
  c0 x.1 x.2.1 x.2.2 - u • p0 x.2.2 - v • q0 x.2.2

theorem kernel_bound (M : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ x : Params, ‖x‖ ≤ M → ∀ z : ℂ, |z.im| ≤ 1 →
      ‖transfer x.1 x.2.1 x.2.2 (phase z)‖ ≤ L := by
  let R := Real.exp (2*π)
  let F (p : Params × ℂ × ℂ) := kernel p.1 p.2.1 p.2.2
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;>
      simp [F,kernel,c0,p0,q0] <;> fun_prop
  have hK := (isCompact_closedBall (0 : Params) M).prod
    ((isCompact_closedBall (0 : ℂ) R).prod (isCompact_closedBall (0 : ℂ) R))
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,fun x hx z hz => ?_⟩
  have ht : ‖phase z‖ ≤ R := by
    rw [norm_phase]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hz).1,Real.pi_pos])
  have hu : ‖(phase z)⁻¹‖ ≤ R := by
    rw [norm_inv,norm_phase,← Real.exp_neg,neg_neg]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp hz).2,Real.pi_pos])
  exact (hC (x,phase z,(phase z)⁻¹)
    ⟨by simpa [Metric.mem_closedBall],by simpa [Metric.mem_closedBall],
      by simpa [Metric.mem_closedBall] using hu⟩).trans (le_abs_self C)

def stepAt (z : ℂ) (p : Params) := transfer p.1 p.2.1 p.2.2 (phase z)

theorem step_hol (z : ℂ) : Hol S (stepAt z) := by
  intro γ hγ x _
  apply AnalyticAt.pi (f := fun i t => stepAt z (γ t) i)
  intro i
  apply AnalyticAt.pi (f := fun j t => stepAt z (γ t) i j)
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [stepAt,transfer,c0,p0,q0] <;> apply Differentiable.analyticAt <;> fun_prop

def block (h : ℝ) (z : ℂ) : ℕ → Params → Mat
  | 0, _ => 1
  | n+1, p => stepAt (z+n*h) p * block h z n p

theorem block_hol (h : ℝ) (z : ℂ) (n : ℕ) : Hol S (block h z n) := by
  induction n with
  | zero => exact fun _ _ _ _ => analyticAt_const
  | succ n ih =>
    exact fun γ hγ x hx => analytic_matrix_mul
      (step_hol (S := S) (z+n*h) γ hγ x hx) (ih γ hγ x hx)

theorem block_norm (h : ℝ) (n : ℕ) (hz : |z.im| ≤ 1) (x : Params)
    (hL : ∀ w : ℂ, |w.im| ≤ 1 → ‖stepAt w x‖ ≤ L) :
    ‖block h z n x‖ ≤ Real.exp (n * (2*L)) := by
  induction n with
  | zero =>
    rw [block,Nat.cast_zero,zero_mul,Real.exp_zero,Matrix.norm_le_iff zero_le_one]
    intro i j
    by_cases hi : i = j <;> simp [Matrix.one_apply,hi]
  | succ n ih =>
    have hU : 2 * ‖stepAt (z+n*h) x‖ ≤ Real.exp (2*L) := by
      have hm := hL (z+n*h) (by simpa using hz)
      linarith [Real.add_one_le_exp (2*L)]
    rw [block,Nat.cast_succ,add_mul,one_mul,add_comm _ (2*L),Real.exp_add]
    exact (AntiDecay.norm_product _ _).trans
      (mul_le_mul hU ih (norm_nonneg _) (Real.exp_pos _).le)

theorem block_bound (hh : 0 < h) (hu : h ≤ 1) (hz : |z.im| ≤ 1)
    (hn : n*h ≤ (2 : ℝ)) (hl : 0 ≤ L)
    (hL : ∀ x ∈ S, ∀ w : ℂ, |w.im| ≤ 1 → ‖stepAt w x‖ ≤ L) :
    Bound h (4*L) S (block h z n) := by
  refine ⟨hh,hu,by positivity,block_hol h z n,fun x hx =>
    (block_norm h n hz x (hL x hx)).trans (Real.exp_le_exp.mpr ?_)⟩
  rw [le_div_iff₀ hh]
  nlinarith [mul_le_mul_of_nonneg_right hn hl]

variable {p : Point} {c : Construction h p.e p.s p.k}
    {W : ℂ → Mat} {X : Mat}

def based {h : ℝ} (p : Point) (c : Construction h p.e p.s p.k)
    (W : ℂ → Mat) (X : Mat) (z : ℂ) := base p.k * inBasis c.D.F W X z

theorem based_det (u : Standard c.D.F W E' s t X) (z : ℂ) : (based p c W X z).det ≠ 0 := by
  rw [based,det_mul]
  exact mul_ne_zero (base_unit p.k).ne_zero (u.inv_basis _)

theorem block_real (u : Standard c.D.F W E' s t X) (z : ℂ) (n : ℕ) :
    block h z n p.params * based p c W X z = based p c W X (z+n*h) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,mul_assoc,ih,Nat.cast_succ,add_mul,one_mul,← add_assoc,
      based,based,u.input,← mul_assoc (base p.k),base_transfer]
    simp only [stepAt,Point.params,AntiDecay.complexify,raw,transfer,
      LaurentEnd.transfer,ConePairing.laurent,id_eq,mul_assoc]

theorem anchor_mul (hw : c.IsOrdinary W) (X : Mat) (y : ℂ) :
    relativeInput c W y * based p c W X (point h 0) = based p c W X (point h y) := by
  have he (w : ℂ) : based p c W X (point h w) = original c W w * X := by
    rw [based,inBasis,original,mul_assoc]
  have hi : IsUnit (original c W 0).det := by rw [AntiDecay.original_det c hw]; exact base_unit _
  rw [relativeInput,he,he,← mul_assoc,mul_assoc (original c W y),nonsing_inv_mul _ hi,mul_one]

theorem right_sample (hw : c.IsOrdinary W) (u : Standard c.D.F W E' s t X)
    {y w : ℂ} (he : point h w + n*h = point h y + 1) :
    ((relativeInput c W y).adjugate * block h (point h w) n p.params * relativeInput c W w) *
      based p c W X (point h 0) =
      based p c W X (point h 0) * (transfer E' s t (project h (point h y)))ᵀ := by
  have ho (z : ℂ) : based p c W X (z+1) =
      based p c W X z * (transfer E' s t (project h z))ᵀ := by
    rw [based,based,u.output,mul_assoc]
  rw [mul_assoc,anchor_mul hw,mul_assoc,block_real u,he,ho,← anchor_mul hw X y,
    ← mul_assoc,← mul_assoc,adjugate_mul,AntiDecay.relativeInput_det c hw,one_smul,one_mul]

open HarperAnchors (InStrip)

theorem pair_short (hu : h ≤ 1) {y w : ℂ} (hy : InStrip h y) (hw : InStrip h w)
    (he : point h w + n*h = point h y + 1) : n*h ≤ (2 : ℝ) := by
  have hr := congrArg Complex.re he
  simp at hr
  linarith [hy.2.1,hw.2.2]

variable {J : Type*} {P : J → Point}
  {C : ∀ j, Construction h (P j).e (P j).s (P j).k} {V : J → ℂ → Mat}
  {K : ℝ}

def sampleCost (K L : ℝ) := |K| + 4*L + 2 + |K| + 2

def Sample (h : ℝ) (P : J → Point)
    (C : ∀ j, Construction h (P j).e (P j).s (P j).k)
    (V : J → ℂ → Mat) (T : ℂ) (A : Params → Mat) : Prop :=
  ∀ (j : J) (E' : ℝ) (s t : ℂ) (X : Mat),
    Standard (C j).D.F (V j) E' s t X →
    A (P j).params * based (P j) (C j) (V j) X (point h 0) =
      based (P j) (C j) (V j) X (point h 0) * (transfer E' s t T)ᵀ

theorem sample (a : WindowAnchors h S K P C V) (hv : ∀ j, (C j).IsOrdinary (V j))
    (hh : 0 < h) (hu : h ≤ 1) (hl : 0 ≤ L)
    (hL : ∀ x ∈ S, ∀ w : ℂ, |w.im| ≤ 1 → ‖stepAt w x‖ ≤ L)
    {x : ℝ} (hx : |x| ≤ h) :
    ∃ (T : ℂ) (A : Params → Mat), ‖T‖ = Real.exp (-(2*π*(x/h))) ∧
      Bound h (sampleCost K L) S A ∧ Sample h P C V T A := by
  obtain ⟨n,y,w,hy,hw,hx',he⟩ := HarperAnchors.pair hh hx
  have hb := block_bound hh hu (z := point h w) (by rw [AntiDecay.point_im]; exact hw.1.trans hu)
    (pair_short hu hy hw he) hl hL
  obtain ⟨A,ha,ga,ea⟩ := a y hy.1 hy.2.1 hy.2.2
  obtain ⟨B,hb',gb,eb⟩ := a w hw.1 hw.2.1 hw.2.2
  have h₁ := Bound.of_uniform (F := A) hh hu ha ga
  have h₂ := Bound.of_uniform (F := B) hh hu hb' gb
  refine ⟨project h (point h y),_,?_,(h₁.adjugate.mul hb).mul h₂,
    fun j E' s t X u => ?_⟩
  · rw [Reflected.norm_project,Reflected.radius,AntiDecay.point_im,hx']
  rw [ea,eb]
  exact right_sample (hv j) u he

end CriticalAMO.Monodromy.WindowAnchors
