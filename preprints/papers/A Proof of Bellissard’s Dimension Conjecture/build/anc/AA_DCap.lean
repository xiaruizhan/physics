module

public import AA_DRegular

/-! # Upper cap of the transported lift, including its constant gauge -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.DGauge
open Matrix SmoothCylinder RealUpper RealWinding.Recip Filter
open Complex (I)
open Tangent (Mat)
open GaussianEnd (phase gaussian gaussian_ne diag_mul)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e e' k : ℝ} {s u : ℂ} {c : Construction h e s k}
  {d : Construction h e' (turn h/s) (-k⁻¹)}

def ratio (h : ℝ) := gaussian h (-(h:ℂ)/2) / gaussian h 0

theorem ratio_ne (h : ℝ) : ratio h ≠ 0 := div_ne_zero (gaussian_ne _ _) (gaussian_ne _ _)

theorem gaussian_sub (hh : h ≠ 0) (z : ℂ) :
    gaussian h (z-h/2) = gaussian h z / root z * ratio h := by
  rw [ratio,gaussian,gaussian,gaussian,gaussian,root,
    ← Complex.exp_sub,← Complex.exp_sub,← Complex.exp_add]
  congr 1
  unfold GaussianEnd.exponent
  have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  ring

theorem cut_gaussian (z : ℂ) :
    cut (phase z) * GaussianEnd.diag (gaussian h z / root z) =
    (root z)⁻¹ • GaussianEnd.diag (gaussian h z) := by
  rw [← root_sq]
  have hn := root_ne z
  have hm := gaussian_ne h z
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cut,GaussianEnd.diag,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp

theorem project_sub (hh : h ≠ 0) (z : ℂ) : project h (z-h/2) = -project h z := by
  rw [project,show (z-h/2)/h = z/h-1/2 by
    have hn : (h:ℂ) ≠ 0 := by exact_mod_cast hh
    field_simp,ChartChoice.phase_sub_half]
  rfl

theorem project_plus (hh : h ≠ 0) (z : ℂ) : project h (z+h/2) = -project h z := by
  have he := project_sub hh (z+h/2)
  rw [add_sub_cancel_right] at he
  rw [he,neg_neg]

theorem K_outer (c : Construction h e s k) (u : ℂ) (z : ℂ) :
    K h s u k z * (c.outer (phase z) * GaussianEnd.diag (gaussian h z)) =
      regular c u (phase z) * GaussianEnd.diag (gaussian h z / root z) := by
  rw [regular_eq (GaussianEnd.phase_ne z),mul_assoc _ (cut _),cut_gaussian,Matrix.mul_smul,
    K,Matrix.smul_mul,mul_assoc]

theorem Data.outer (a : Data h e e' k s u) (c : Construction h e s k)
    (d : Construction h e' (turn h/s) (-k⁻¹)) (hd : Gauss.SmallDivisor h) :
    ∃ R : Mat, R.det ≠ 0 ∧ ChartChoice.Diag R ∧
      ∀ᶠ x in 𝓝 (0:ℂ), regular c u x = d.outer (x / turn h) * R := by
  have he := (regular_analytic c u).comp_of_eq (f:=fun x => turn h*x)
    (by fun_prop) (mul_zero _)
  obtain ⟨R,hr,hdiag,heq⟩ := ChartChoice.relative_germ hd d.outer_analytic he
    (d.outer_det.self_of_nhds.trans_ne one_ne_zero)
    (by simp only [Function.comp_apply,mul_zero,regular_det]; exact a.reg)
    (ChartChoice.outer_law d) (a.regular_law c)
  have ht : Tendsto (fun x => x / turn h) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (turn h)).tendsto (0:ℂ)
  refine ⟨R,hr,hdiag,?_⟩
  filter_upwards [ht.eventually heq] with x hx
  simpa only [Function.comp_apply,mul_div_cancel₀ _ (turn_ne h)] using hx

theorem Data.align_top (a : Data h e e' k s u) (c : Construction h e s k)
    (d : Construction h e' (turn h/s) (-k⁻¹)) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, project h z = t →
      K h s u k z * c.D.F.E z = d.D.F.E (z-h/2) * L := by
  obtain ⟨R,hr,hdg,he⟩ := a.outer c d hd
  let r := (ratio h)⁻¹
  have hn : r ≠ 0 := inv_ne_zero (ratio_ne _)
  refine ⟨R * GaussianEnd.diag r,by rw [det_mul,GaussianEnd.det_diag hn,mul_one]; exact hr,?_⟩
  filter_upwards [ChartChoice.near_phase hh he, mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0:ℂ) (lt_min c.D.pos d.D.pos))] with t ht ht' z hz
  rw [Metric.mem_ball,dist_zero_right,← hz,lt_min_iff] at ht'
  have hzd : ‖project h (z-h/2)‖ < d.D.δ := by
    rw [project_sub hh.ne',norm_neg]
    exact ht'.2
  have hg : gaussian h z / root z = gaussian h (z-h/2) * r := by
    rw [gaussian_sub hh.ne',mul_assoc,show ratio h*r = 1 from mul_inv_cancel₀ (ratio_ne h),mul_one]
  rw [c.split_top ht'.1,d.split_top hzd,K_outer,ht z hz,phase_sub,hg,diag_mul]
  rw [mul_assoc (d.outer _) R,← mul_assoc R,← hdg]
  simp only [mul_assoc]

def push (h : ℝ) (s u : ℂ) (k : ℝ) (A : ℂ → Mat) (z : ℂ) :=
  K h s u k (z+h/2) * A (z+h/2)

theorem Data.lift (a : Data h e e' k s u) {A : ℂ → Mat}
    (b : ChartChoice.Lift h (realTransfer e s k) A) :
    ChartChoice.Lift h (realTransfer e' (turn h/s) (-k⁻¹)) (push h s u k A) where
  entire := entire_mul (K_entire.comp (show
    Differentiable ℂ (fun z : ℂ => z+h/2) by fun_prop))
    (b.entire.comp (show Differentiable ℂ (fun z : ℂ => z+h/2) by fun_prop))
  det z := by simp only [push,det_mul,K_det,b.det]
  inv z := by rw [push,det_mul,K_det]; exact mul_ne_zero a.reg (b.inv _)
  real z := by
    have hc : conj (z+h/2) = conj z + h/2 := by
      simp [show conj (2:ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
    rw [push,push,Matrix.map_mul,← hc,a.real,b.real]
  input z := by
    have he := a.transfer (z+h/2)
    rw [add_sub_cancel_right] at he
    rw [push,push,add_right_comm z,b.input,← mul_assoc,← he,mul_assoc]

theorem Data.push_top (a : Data h e e' k s u) (d : Construction h e' (turn h/s) (-k⁻¹))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) {W : ℂ → Mat} (hw : c.IsOrdinary W) :
    ∃ V : ℂ → Mat, AnalyticAt ℂ V 0 ∧ (V 0).det ≠ 0 ∧
      ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, project h z = t →
        push h s u k (c.D.F.lift W) z = d.D.F.E z * V t := by
  obtain ⟨R,hR,hcap⟩ := a.align_top c d hh hd
  refine ⟨fun t => R * W (-t),analytic_matrix_mul analyticAt_const
    ((hw.near_top c.N).comp_of_eq (f:=fun t => -t) (by fun_prop) neg_zero),?_,?_⟩
  · rw [det_mul,hw.det,mul_one]
    exact hR
  filter_upwards [ChartChoice.neg_zero_limit.eventually hcap] with t ht z hz
  have he : project h (z+h/2) = -t := by rw [project_plus hh.ne',hz]
  rw [push,SmoothCylinder.Frame.lift,← mul_assoc,ht (z+h/2) he,add_sub_cancel_right,he,mul_assoc]

end CriticalAMO.Monodromy.DGauge
