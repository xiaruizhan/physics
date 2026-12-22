module

public import AA_W3Gauge
public import AA_ChartInvolution
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! # Holomorphic reciprocal gauge (U48)

The variable τ is exp(π i z), so τ² = ξ in the Laurent coordinate.
The gauge is antiperiodic but its product with τ is polynomial in ξ.
Retain a free normalization u, permitting a positive real choice.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.DGauge
open Matrix SmoothCylinder RealUpper RealWinding.Recip Cohomology
open Complex (I)
open Tangent (Mat)
open GaussianEnd (phase)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

def root (z : ℂ) := Complex.exp (π*z*I)

theorem root_ne (z : ℂ) : root z ≠ 0 := Complex.exp_ne_zero _

theorem root_sq (z : ℂ) : root z ^ 2 = phase z := by
  rw [root,sq,phase,← Complex.exp_add]
  congr 1
  ring

theorem root_step (z : ℂ) (h : ℝ) : root (z+h) = turn h * root z := by
  rw [root,root,turn,← Complex.exp_add]
  congr 1
  ring

theorem root_one (z : ℂ) : root (z+1) = -root z := by
  simpa [show turn 1 = -1 by simp [turn,Complex.exp_pi_mul_I]] using root_step z 1

theorem turn_sq (h : ℝ) : turn h ^ 2 = rotation h := by
  rw [← phase_turn]
  simp [phase,Cohomology.rotation,Circle.coe_exp]

def core (H s t x : ℂ) : Mat := !![0,1;-t*s*x/H^2,t+s*x/H^2]

theorem core_eq (H s t τ : ℂ) (hn : τ ≠ 0) :
    Z * (ChartTransition.D H s t τ)ᵀ = τ⁻¹ • core H s t (τ^2) := by
  rw [ChartTransition.D_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Z,core,Matrix.mul_apply,Fin.sum_univ_two] <;> field_simp
  ring

theorem core_det (H s t x : ℂ) : (core H s t x).det = t*s*x/H^2 := by
  simp [core,Matrix.det_fin_two,neg_div]

def C (H s u : ℂ) (k : ℝ) (x : ℂ) : Mat :=
  (base (-k⁻¹))⁻¹ * (u • core H s (I*k) x) * base k

def K (h : ℝ) (s u : ℂ) (k : ℝ) (z : ℂ) : Mat :=
  (root z)⁻¹ • C (turn h) s u k (phase z)

variable {h e e' k : ℝ} {H s u x : ℂ}

theorem C_analytic : AnalyticAt ℂ (C H s u k) x := by
  refine analytic_matrix_mul (analytic_matrix_mul analyticAt_const
    ?_) analyticAt_const
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  fin_cases i <;> fin_cases j <;> simp [core] <;> fun_prop

theorem K_entire : Differentiable ℂ (K h s u k) := by
  intro z
  have hc := (C_analytic (H:=turn h) (s:=s) (u:=u) (k:=k) (x:=phase z)).differentiableAt
  exact ((show DifferentiableAt ℂ root z by unfold root; fun_prop).inv (root_ne z)).smul
    (hc.comp z (by unfold phase; fun_prop))

theorem K_one (z : ℂ) : K h s u k (z+1) = - K h s u k z := by
  rw [K,K,root_one,GaussianEnd.phase_unit,inv_neg,neg_smul]

theorem K_real_axis (hk : k ≠ 0) (hu : u*(I*k)*s/(turn h)^2 = (|k|:ℝ) * conj u)
    (x : ℝ) : K h s u k x = gauge k (u*(turn x)⁻¹) := by
  have he : root x = turn x := rfl
  rw [K,C,he,phase_turn,← Matrix.smul_mul,← Matrix.mul_smul,
    smul_comm,← core_eq _ _ _ _ (turn_ne x),
    ← wire_eq hk (turn_unit x) hu]
  rw [mul_assoc,← gauge_eq hk,← mul_assoc,nonsing_inv_mul _ (base_unit _),one_mul]

theorem K_direct (hk : k ≠ 0) (hu₀ : ‖u‖ = 1)
    (hu : u*(I*k)*s/(turn h)^2 = (|k|:ℝ) * conj u) (x : ℝ) :
    RealWinding.Direct (K h s u k x) := by
  rw [K_real_axis hk hu]
  exact gauge_direct hk (by simp [hu₀])

structure Data (h e e' k : ℝ) (s u : ℂ) : Prop where
  nonzero : k ≠ 0
  phase_unit : ‖s‖ = 1
  surface : Surface e s k
  energy : (e':ℂ) = ChartTransition.nextE (turn h) s (I*k)
  norm : ‖u‖ = 1
  align : u*(I*k)*s/(turn h)^2 = (|k|:ℝ) * conj u

theorem mat_real_ext {A B : ℂ → Mat} (ha : Differentiable ℂ A)
    (hb : Differentiable ℂ B) (he : ∀ y : ℝ, A y = B y) : A = B := by
  have ht : Filter.Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Complex.ofReal_ne_zero.mpr hy
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ))
    (fun z _ => ha.analyticAt z) (fun z _ => hb.analyticAt z)
  intro hn
  obtain ⟨x,hx⟩ := (ht.eventually hn).exists
  exact hx (he x)

namespace Data
variable (a : Data h e e' k s u)
include a

theorem real (z : ℂ) :
    (K h s u k (conj z)).map (starRingEnd ℂ) = K h s u k z := by
  have he : Reflected.mirror (K h s u k) = K h s u k := by
    apply mat_real_ext (fun w => (Reflected.mirror_analytic
      (K_entire.analyticAt (conj w))).differentiableAt) K_entire
    intro x
    rw [Reflected.mirror,Complex.conj_ofReal]
    ext i j
    exact (K_direct a.nonzero a.norm a.align x).1 i j
  exact congrFun he z

theorem transfer (z : ℂ) :
    realTransfer e' (turn h/s) (-k⁻¹) (z-h/2) * K h s u k z =
      K h s u k (z+h) * realTransfer e s k z := by
  refine congrFun (mat_real_ext
    (entire_mul ((RealUpper.entire _ _ _).comp (show
      Differentiable ℂ (fun z : ℂ => z-h/2) by fun_prop)) K_entire)
    (entire_mul (K_entire.comp (show Differentiable ℂ (fun z : ℂ => z+h) by fun_prop))
      (RealUpper.entire _ _ _)) ?_) z
  intro y
  simp only [Function.comp_apply,← Complex.ofReal_add,K_real_axis a.nonzero a.align]
  simpa [sub_eq_add_neg] using gauge_transfer a.nonzero a.phase_unit a.surface a.energy a.align y

end Data

def factor (H s u : ℂ) (k : ℝ) : ℂ :=
  ((base (-k⁻¹))⁻¹).det * (u^2 * (I*k*s/H^2)) * (base k).det

theorem C_det (x : ℂ) : (C H s u k x).det = factor H s u k * x := by
  rw [C,det_mul,det_mul,det_smul,core_det]
  simp only [Fintype.card_fin,factor]
  ring

theorem K_det (z : ℂ) : (K h s u k z).det = factor (turn h) s u k := by
  rw [K,det_smul,C_det,Fintype.card_fin,inv_pow,root_sq]
  have hn := GaussianEnd.phase_ne z
  field_simp

theorem Data.reg (a : Data h e e' k s u) : factor (turn h) s u k ≠ 0 := by
  rw [← K_det (0:ℝ)]
  exact fun hz => (K_direct a.nonzero a.norm a.align 0).2.ne' (by rw [hz]; rfl)

end CriticalAMO.Monodromy.DGauge
