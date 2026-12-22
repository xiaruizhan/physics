module

public import AA_DGauge
import Mathlib.Analysis.Calculus.DSlope

/-! # Removing the apparent pole in the germ under reciprocal change -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.DGauge
open Matrix SmoothCylinder RealUpper RealWinding.Recip Filter
open Complex (I)
open Tangent (Mat)
open GaussianEnd (phase)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e e' k : ℝ} {s u : ℂ} {c : Construction h e s k}

def cut (x : ℂ) : Mat := !![1,0;0,x⁻¹]

def rawEnd (c : Construction h e s k) (u : ℂ) (x : ℂ) :=
  C (turn h) s u k x * c.outer x

theorem rawEnd_analytic (c : Construction h e s k) (u : ℂ) :
    AnalyticAt ℂ (rawEnd c u) 0 :=
  analytic_matrix_mul C_analytic c.outer_analytic

theorem rawEnd_zero (c : Construction h e s k) (u : ℂ) (i : Fin 2) :
    rawEnd c u 0 i 1 = 0 := by
  rw [rawEnd,C,Construction.outer,c.germ_spec.center]
  rw [mul_assoc _ (base k),← mul_assoc (base k),← mul_assoc (base k),
    mul_nonsing_inv _ (base_unit _),one_mul]
  simp only [mul_assoc]
  simp [Matrix.mul_apply,Fin.sum_univ_two,core,adjust]

def regular (c : Construction h e s k) (u : ℂ) (x : ℂ) : Mat :=
  Matrix.of fun i j => if j = 0 then rawEnd c u x i 0 else
    dslope (fun z => rawEnd c u z i 1) 0 x

theorem regular_analytic (c : Construction h e s k) (u : ℂ) :
    AnalyticAt ℂ (regular c u) 0 := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact ChartChoice.entry (rawEnd_analytic c u) i 0
  exact (ChartChoice.entry (rawEnd_analytic c u) i 1).dslope 0

theorem regular_eq {x : ℂ} (hx : x ≠ 0) :
    regular c u x = C (turn h) s u k x * c.outer x * cut x := by
  change regular c u x = rawEnd c u x * cut x
  ext i j
  fin_cases j <;> simp [regular,cut,Matrix.mul_apply,Fin.sum_univ_two,dslope_of_ne _ hx,
    rawEnd_zero,slope_def_field,div_eq_mul_inv]

theorem regular_det (c : Construction h e s k) (u : ℂ) :
    (regular c u 0).det = factor (turn h) s u k := by
  have he : ∀ᶠ x in 𝓝[≠] (0:ℂ), (regular c u x).det = factor (turn h) s u k := by
    filter_upwards [self_mem_nhdsWithin,c.outer_det.filter_mono nhdsWithin_le_nhds] with x hx hd
    rw [regular_eq hx,det_mul,det_mul,hd,C_det]
    change x ≠ 0 at hx
    simp [cut,det_fin_two,hx]
  exact tendsto_nhds_unique_of_eventuallyEq
    ((ChartTransition.det_analytic (regular_analytic c u)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds) tendsto_const_nhds he

theorem phase_sub (h : ℝ) (z : ℂ) : phase (z-h/2) = phase z / turn h := by
  rw [phase,phase,turn,← Complex.exp_sub]
  congr 1
  ring

theorem phase_onto {x : ℂ} (hx : x ≠ 0) : ∃ z : ℂ, phase z = x := by
  refine ⟨sheet 1 x x,?_⟩
  simpa [project] using project_sheet (show (1:ℝ) ≠ 0 by norm_num) hx hx

theorem Data.core_law (a : Data h e e' k s u) {x : ℂ} (hx : x ≠ 0) :
    ChartChoice.edge e' (turn h/s) (-k⁻¹) (x / turn h) * C (turn h) s u k x =
      (turn h)⁻¹ • (C (turn h) s u k (Cohomology.rotation h*x) * ChartChoice.edge e s k x) := by
  obtain ⟨z,rfl⟩ := phase_onto hx
  have he := a.transfer z
  change ChartChoice.edge e' (turn h/s) (-k⁻¹) (phase (z-h/2)) * K h s u k z =
    K h s u k (z+h) * ChartChoice.edge e s k (phase z) at he
  rw [K,K,phase_sub,root_step,mul_inv,GaussianEnd.phase_add,Matrix.mul_smul,
    Matrix.smul_mul,mul_comm (turn h)⁻¹,← smul_smul] at he
  exact smul_right_injective _ (inv_ne_zero (root_ne z)) he

theorem twist_cut (h : ℝ) {x : ℂ} (hx : x ≠ 0) :
    (turn h)⁻¹ • (ChartChoice.twist x * cut x) =
      cut (Cohomology.rotation h*x) * ChartChoice.twist (x / turn h) := by
  have hn := turn_ne h
  rw [← turn_sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ChartChoice.twist,OrdinaryRigidity.gauge,cut,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp

theorem Data.regular_law (a : Data h e e' k s u) (c : Construction h e s k) :
    ChartChoice.GermLaw h (ChartChoice.edge e' (turn h/s) (-k⁻¹))
      (fun x => regular c u (turn h*x)) := by
  have ht : Tendsto (fun x => turn h * x) (𝓝[≠] (0:ℂ)) (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : Tendsto (fun x => turn h * x) (𝓝 (0:ℂ)) (𝓝 0) := by
        simpa using (show Continuous (fun x => turn h * x) by fun_prop).tendsto 0
      exact h0.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx using mul_ne_zero (turn_ne h) hx
  filter_upwards [ht.eventually (ChartChoice.outer_law c),self_mem_nhdsWithin] with x he hx
  let y := turn h*x
  have hy : y ≠ 0 := mul_ne_zero (turn_ne h) hx
  have hz : Cohomology.rotation h * y ≠ 0 := by
    rw [← turn_sq]
    exact mul_ne_zero (pow_ne_zero _ (turn_ne h)) hy
  change ChartChoice.edge e s k y * c.outer y =
    c.outer (Cohomology.rotation h*y) * ChartChoice.twist y at he
  have hv : turn h * (Cohomology.rotation h*x) = Cohomology.rotation h*y := by
    unfold y; ring
  have hw : y / turn h = x := mul_div_cancel_left₀ _ (turn_ne h)
  rw [hv,regular_eq hy,regular_eq hz,← mul_assoc,← mul_assoc]
  have law := a.core_law hy
  rw [hw] at law
  rw [law,Matrix.smul_mul,Matrix.smul_mul,mul_assoc _ (ChartChoice.edge e s k y),he]
  have hv' := twist_cut h hy
  rw [hw] at hv'
  simp only [mul_assoc,← Matrix.mul_smul,hv']

end CriticalAMO.Monodromy.DGauge
