module

public import AA_OrientationSpec

/-! # The three sample identities and the common oriented factor -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding ConePositive GaussianEnd
open Monodromy (Point)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {A A' B B' U : Mat} {q : Point} {b : Samples}

theorem bracket_trans (ha : A*U = U*A') (hb : B*U = U*B') :
    bracket A B * U = U * bracket A' B' := by
  simp only [bracket,sub_mul,mul_sub,mul_assoc,hb,ha,← mul_assoc A U,← mul_assoc B U]

def physicalSamples (q : Point) : Samples :=
  (Chart.matrix q 0, Chart.matrix q (1/2), Chart.matrix q (1/4))

theorem zero_q (q : Point) : (physicalSamples q).1 = Chart.physical q.e q.s.re q.k 1 0 := by
  simp [physicalSamples,Chart.matrix_eq,phase]

theorem half_q (q : Point) : (physicalSamples q).2.1 = Chart.physical q.e q.s.re q.k (-1) 0 := by
  have ht : phase (↑(1/2:ℝ) : ℂ) = -1 := by
    rw [phase]
    convert Complex.exp_pi_mul_I using 2
    push_cast
    ring
  simp only [physicalSamples,Chart.matrix_eq,ht]
  simp

theorem quarter_q (q : Point) : (physicalSamples q).2.2 = Chart.physical q.e q.s.re q.k 0 1 := by
  have ht : phase (↑(1/4:ℝ) : ℂ) = I := by
    rw [phase]
    convert Complex.exp_pi_div_two_mul_I using 2
    push_cast
    ring
  simp only [physicalSamples,Chart.matrix_eq,ht]
  simp

theorem physical_E (q : Point) : (physicalSamples q).2.2.trace = q.e := by
  have hn : (r q.k:ℂ) ≠ 0 := by exact_mod_cast (r_pos _).ne'
  rw [quarter_q]
  simp [Chart.physical,trace_fin_two]
  field_simp
  ring

theorem physical_X (q : Point) :
    X (physicalSamples q) = !![-2*((r q.k:ℂ)+1),0;0,2*((r q.k:ℂ)-1)] := by
  rw [X,zero_q,half_q]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Chart.physical] <;> ring

theorem physical_Y (q : Point) :
    Y (physicalSamples q) = !![0,2*(q.k:ℂ);2*(q.k:ℂ),0] := by
  rw [Y,C,zero_q,half_q,quarter_q]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Chart.physical] <;> ring

def skew (a : ℝ) : Mat := !![0,a;-a,0]

theorem physical_K (q : Point) :
    bracket (X (physicalSamples q)) (Y (physicalSamples q)) = skew (-8*r q.k*q.k) := by
  rw [physical_X,physical_Y]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bracket,skew] <;> ring

theorem physical_S (q : Point) :
    bracket (X (physicalSamples q)) (bracket (X (physicalSamples q)) (C (physicalSamples q))) =
      skew (32*r q.k^3*q.s.re) := by
  rw [physical_X,C,zero_q,half_q]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [bracket,Matrix.mul_apply,Fin.sum_univ_two,Matrix.sub_apply,Matrix.add_apply] <;>
    simp [Chart.physical,skew] <;> ring

def weight (U : Mat) : ℝ := ((U 0 0).re^2+(U 0 1).re^2)/U.det.re

theorem weight_neg (hr : IsReal U) (hd : U.det.re < 0) : weight U < 0 := by
  have hh : (U 0 0).re ≠ 0 ∨ (U 0 1).re ≠ 0 := by
    by_contra! h
    simp [det_fin_two,Complex.mul_re,h.1,h.2,hr.im] at hd
  apply div_neg_of_pos_of_neg _ hd
  rcases hh with hx|hx <;> positivity

theorem skew_entry (hr : IsReal U) (hd : U.det.re < 0) {a : ℝ} (he : A*U = U*skew a) :
    (A 0 1).re = weight U*a := by
  have h₁ := congrArg (fun T : Mat => (T 0 0).re) he
  have h₂ := congrArg (fun T : Mat => (T 0 1).re) he
  simp [skew,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,hr.im] at h₁ h₂
  rw [weight,div_mul_eq_mul_div,eq_div_iff hd.ne]
  simp [det_fin_two,Complex.mul_re,hr.im]
  linear_combination (U 0 0).re * h₂ - (U 0 1).re * h₁

end CriticalAMO.Orientation
