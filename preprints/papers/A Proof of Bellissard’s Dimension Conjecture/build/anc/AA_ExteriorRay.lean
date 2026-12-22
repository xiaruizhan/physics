module

public import AA_ExteriorSource
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A single entire exterior ray including both singularities of the charts

Keep s fixed and multiply k by exp(-z). Eliminating the apparent
division by k leaves an entire expression for the energy, also at
k = 0. At |k| = 1 the energy gain is quadratic and is still strict.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors HalfShift.Chart Filter Set RealUpper
open AntiDecay (RealParams complexify)
open Complex (I)
open scoped Topology

variable {p : Point} {t : ℝ}

def realData (p : Point) : RealParams := (p.e,p.s,p.k)

def liftE (e k t : ℝ) := e * (Real.exp t + k^2 * Real.exp (-t)) / (1 + k^2)

def ray (v : RealParams) (z : ℂ) : Params :=
  (v.1 * (Complex.exp z + (v.2.2:ℂ)^2 * Complex.exp (-z)) / ((1+v.2.2^2:ℝ):ℂ),
    v.2.1,I * (v.2.2 * Complex.exp (-z)))

theorem ray_zero (v : RealParams) : ray v 0 = complexify v := by
  have hn : ((1+v.2.2^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1+v.2.2^2:ℝ) ≠ 0)
  simp only [ray,complexify,neg_zero,Complex.exp_zero,mul_one]
  rw [show (1+(v.2.2:ℂ)^2 : ℂ) = ((1+v.2.2^2:ℝ):ℂ) by push_cast; rfl,mul_div_cancel_right₀ _ hn]

theorem ray_entire (v : RealParams) : Differentiable ℂ (ray v) := by
  unfold ray
  fun_prop

theorem ray_cont : Continuous (fun x : RealParams × ℂ => ray x.1 x.2) := by
  unfold ray
  refine Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) ?_) (by fun_prop)
  intro x
  exact_mod_cast (by positivity : (1+x.1.2.2^2:ℝ) ≠ 0)

theorem liftE_cont :
    Continuous (fun x : RealParams × ℝ => liftE x.1.1 x.1.2.2 x.2) := by
  unfold liftE
  exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem ray_real (v : RealParams) (t : ℝ) :
    ray v t = complexify (liftE v.1 v.2.2 t,v.2.1,v.2.2 * Real.exp (-t)) := by
  simp [ray,complexify,liftE,Complex.ofReal_exp]

theorem along_surface (p : Point) (t : ℝ) :
    Surface (liftE p.e p.k t) p.s (p.k * Real.exp (-t)) := by
  have hk : 1+(p.k:ℂ)^2 ≠ 0 := by exact_mod_cast (by positivity : (1+p.k^2:ℝ) ≠ 0)
  have hp := p.surface
  unfold Surface at *
  rw [liftE,Real.exp_neg]
  push_cast
  field_simp
  rw [mul_pow,Complex.I_sq] at hp
  simp only [Complex.I_sq]
  linear_combination (Complex.exp t ^2 + (p.k:ℂ)^2) * hp

def along (p : Point) (t : ℝ) : Point :=
  ⟨liftE p.e p.k t,p.s,p.k * Real.exp (-t),p.phase_unit,along_surface p t⟩

theorem along_params (p : Point) (t : ℝ) :
    ray (realData p) t = (along p t).params := ray_real _ _

theorem along_normal (hn : p.k = 0 → p.s = -1) (t : ℝ) :
    (along p t).k = 0 → (along p t).s = -1 :=
  fun h => hn ((mul_eq_zero.mp h).resolve_right (Real.exp_pos _).ne')

theorem lift_lower {k t : ℝ} (hk : |k| ≤ 1) (ht : 0 ≤ t) :
    4 * Real.cosh t ≤ liftE 4 k t := by
  have hl : k^2 ≤ 1 := by nlinarith [sq_abs k,abs_nonneg k]
  have hb : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  rw [liftE,Real.cosh_eq,le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

theorem enters (he : p.e = 4) (hk : |p.k| ≤ 1) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ v in 𝓝 (realData p), ∀ t ∈ Icc r R,
      4 + η ≤ liftE v.1 v.2.2 t ∧ |v.2.2 * Real.exp (-t)| ≤ 1 := by
  have hu := Real.one_lt_cosh.mpr hr.ne'
  let η := 2*(Real.cosh r-1)
  refine ⟨η,by unfold η; linarith,?_⟩
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t ht
  have ht' : 0 < t := hr.trans_le ht.1
  have h₁ : 4 + η < liftE (realData p).1 (realData p).2.2 t := by
    simp only [realData,he]
    have hm := Real.cosh_strictMonoOn.monotoneOn (mem_Ici.mpr hr.le)
      (mem_Ici.mpr ht'.le) ht.1
    unfold η
    linarith [lift_lower hk ht'.le]
  have h₂ : |(realData p).2.2 * Real.exp (-t)| < 1 := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le hk).trans_lt
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht'))
  have hc : Continuous (fun x : RealParams × ℝ => |x.1.2.2 * Real.exp (-x.2)|) := by fun_prop
  filter_upwards [(liftE_cont.tendsto (realData p,t)).eventually (lt_mem_nhds h₁),
    (hc.tendsto (realData p,t)).eventually (gt_mem_nhds h₂)] with x hx hy
  exact ⟨hx.le,hy.le⟩

theorem within {S : Set Params} (hs : S ∈ 𝓝 p.params) (he : p.e = 4) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ v in 𝓝 (realData p),
      (∀ z : ℂ, ‖z‖ ≤ R → ray v z ∈ S) ∧
      ∀ t : ℝ, |t| ≤ R → liftE v.1 v.2.2 t ≤ 5 := by
  have h₀ : ray (realData p) 0 = p.params := ray_zero _
  have h₁ : liftE (realData p).1 (realData p).2.2 0 < 5 := by
    simp only [realData,liftE,he,neg_zero,Real.exp_zero,mul_one,
      mul_div_cancel_right₀ _ (by positivity : 1+p.k^2 ≠ 0)]
    norm_num
  obtain ⟨a,ha,ha'⟩ := Metric.eventually_nhds_iff.mp
    ((ray_cont.tendsto (realData p,0)).eventually (show ∀ᶠ x in 𝓝 (ray (realData p) 0),
      x ∈ S from h₀.symm ▸ hs))
  obtain ⟨b,hb,hb'⟩ := Metric.eventually_nhds_iff.mp
    ((liftE_cont.tendsto (realData p,0)).eventually (gt_mem_nhds h₁))
  refine ⟨min a b / 2,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds (realData p) (lt_min ha hb)] with v hv
  obtain ⟨hva,hvb⟩ := lt_min_iff.mp (Metric.mem_ball.mp hv)
  constructor
  · intro z hz
    apply ha' (y := (v,z))
    rw [Prod.dist_eq,max_lt_iff,dist_zero_right]
    exact ⟨hva,by linarith [min_le_left a b]⟩
  · intro t ht
    apply le_of_lt (hb' (y := (v,t)) ?_)
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,sub_zero]
    exact ⟨hvb,by linarith [min_le_right a b]⟩

end CriticalAMO.Monodromy.Exterior
