module

public import AA_StabilityAlgebra

/-! # Smooth coefficients and local bounds in the real basis -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy RealUpper GaussianEnd
open CriticalAMO.Orientation (Params)
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise NNReal

@[local fun_prop] private theorem ofReal_ct {x : ℝ} :
    ContDiffAt ℝ 1 Complex.ofReal x := Complex.ofRealCLM.contDiff.contDiffAt

theorem cdBase (x : Params) :
    ContDiffAt ℝ 1 (fun v : Params => base v.2.2) x := by
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [base,ConePositive.r] <;>
    fun_prop (disch := positivity)

theorem cdBaseDet (x : Params) :
    ContDiffAt ℝ 1 (fun v : Params => (base v.2.2).det) x := by
  simp only [base_det,ConePositive.r]
  fun_prop (disch := positivity)

theorem cdBaseInv (x : Params) :
    ContDiffAt ℝ 1 (fun v : Params => (base v.2.2)⁻¹) x := by
  have hu := (cdBaseDet x).inv (base_unit x.2.2).ne_zero
  have ha := (cdAdj _).comp x (cdBase x)
  simp only [Matrix.inv_def,Ring.inverse_eq_inv]
  exact cdMat fun i j => hu.mul (cdEntry ha i j)

theorem cdAdjust (x : Params) :
    ContDiffAt ℝ 1 (fun v : Params => adjust v.2.2) x := by
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adjust]
  all_goals first | exact (cdBaseDet x).neg | exact contDiffAt_const

theorem cdC (x : Params) :
    ContDiffAt ℝ 1 (fun v : Params => c0 v.1 v.2.1 (I*v.2.2)) x := by
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [c0] <;> fun_prop

theorem cdP (x : Params) : ContDiffAt ℝ 1 (fun v : Params => p0 (I*v.2.2)) x := by
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p0] <;> fun_prop

theorem cdQ (x : Params) : ContDiffAt ℝ 1 (fun v : Params => q0 (I*v.2.2)) x := by
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [q0] <;> fun_prop

theorem local_system (p : Point) (z : ℂ) : Local p z system := by
  have a := param p z
  have hp : ContinuousAt phase z := by unfold phase; fun_prop
  have hn := independent p (hp.inv₀ (phase_ne z))
  exact ((a.smooth (cdBaseInv _)).mul (((a.smooth (cdC _)).sub
    ((independent p hp).smul (a.smooth (cdP _)))).sub (hn.smul (a.smooth (cdQ _))))).mul
      (a.smooth (cdBase _))

end CriticalAMO.Stability
