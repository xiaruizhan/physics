module

public import AA_BoundedOrbit

/-! # A two-integer identity for transfer solutions

After multiplication by the symplectic matrix, the output shift cancels
a step of the second orbit. No product over a variable-length interval
or counting of returns is needed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter MeasureTheory Set Metric
open Tangent (Mat)
open FrameSection (Vec)
open scoped Topology Matrix.Norms.Elementwise

variable {h x : ℝ} {M N B : ℂ → Mat} {u w : ℤ → Vec}

def SL (M : ℂ → Mat) : Prop := ∀ z, (M z).det = 1

def J : Mat := !![0,-1;1,0]

theorem transpose_cancel (X : Mat) (hx : X.det = 1) : Xᵀ * J * X = J := by
  rw [det_fin_two] at hx
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination hx | linear_combination -hx

structure Grid (h : ℝ) (M N : ℂ → Mat) where
  A : ℝ → Mat
  ε : ℂ
  δ : ℝ
  positive : 0 < h
  sign : ε * ε = 1
  norm_sign : ‖ε‖ = 1
  unit : ∀ y, IsUnit (A y).det
  cont : Continuous A
  cont_inv : Continuous (fun y => (A y)⁻¹)
  input : ∀ y, A (y+h) = ε • (M y * A y)
  output : ∀ y, A (y+1) * N ((y/h+δ : ℝ) : ℂ) = A y
  period : Function.Periodic N 1

theorem Step.grid (H : Step h M N) (hh : 0 < h) (hn : SL N) (hp : Function.Periodic N 1) :
    Nonempty (Grid h M N) := by
  obtain ⟨B,ε,δ,D,hε,hD,hb,hd,hi,ho⟩ := H
  let A : ℝ → Mat := fun y => B y * J
  have ha : Continuous A :=
    (hb.continuous.comp Complex.continuous_ofReal).matrix_mul continuous_const
  have hdet (y : ℝ) : (A y).det = D := by
    simp [A,det_mul,hd,show J.det = 1 by simp [J,det_fin_two]]
  refine ⟨A,ε,δ,hh,?_,?_,fun y => by rw [hdet]; exact isUnit_iff_ne_zero.mpr hD,
    ha,?_,fun y => ?_,fun y => ?_,hp⟩
  · rcases hε with rfl|rfl <;> simp
  · rcases hε with rfl|rfl <;> simp
  · simp only [Matrix.inv_def,hdet]
    exact (continuous_const (y := Ring.inverse D)).smul (CriticalAMO.Frame.adj_cont.comp ha)
  · dsimp only [A]
    rw [Complex.ofReal_add,hi,smul_mul_assoc,mul_assoc]
  · dsimp only [A]
    push_cast
    rw [ho,mul_assoc, mul_assoc,← mul_assoc _ J,transpose_cancel _ (hn _)]

theorem Orbit.unique (hm : SL M) (hu : Orbit h x M u) (hw : Orbit h x M w)
    (he : u 0 = w 0) : u = w := by
  funext n
  induction n using Int.induction_on with
  | zero => exact he
  | succ n ih => rw [hu,hw,ih]
  | pred n ih =>
    let j : ℤ := -(n : ℤ) - 1
    have he' : u (j+1) = w (j+1) := by simpa [j] using ih
    rw [hu,hw] at he'
    exact mulVec_injective_of_det_ne_zero ((hm _).trans_ne one_ne_zero) he'

namespace Grid

variable (G : Grid h M N)

def phase (G : Grid h M N) (x : ℝ) := x/h + G.δ

def down (G : Grid h M N) (x : ℝ) (v : Vec) (m : ℤ) :=
  (G.A (x+m))⁻¹ *ᵥ v

def up (G : Grid h M N) (x : ℝ) (v : Vec) (n : ℤ) :=
  G.ε ^ n • (G.A (x+n*h) *ᵥ v)

theorem down_eq (x : ℝ) (v : Vec) (m : ℤ) :
    G.A (x+m) *ᵥ G.down x v m = v := by
  rw [down,mulVec_mulVec,mul_nonsing_inv _ (G.unit _),one_mulVec]

theorem up_orbit (x : ℝ) (v : Vec) : Orbit h x M (G.up x v) := by
  intro n
  have hε : G.ε ≠ 0 := left_ne_zero_of_mul (G.sign.trans_ne one_ne_zero)
  rw [up,up,Int.cast_add,Int.cast_one,add_mul,one_mul,← add_assoc,G.input,
    smul_mulVec,smul_smul,zpow_add₀ hε,zpow_one,mul_assoc,G.sign,mul_one,
    mulVec_smul,mulVec_mulVec]

theorem phase_eq (x : ℝ) (n m : ℤ) :
    N (((x+n*h+m)/h+G.δ : ℝ) : ℂ) =
      N ((G.phase x + m*Gauss.step h : ℝ) : ℂ) := by
  have hn : h ≠ 0 := G.positive.ne'
  have he : (x+n*h+m)/h+G.δ =
      G.phase x + m*Gauss.step h + ((n+m*(Gauss.digit h : ℤ) : ℤ) : ℝ) := by
    simp only [phase,Gauss.step,Int.cast_add,Int.cast_mul,Int.cast_natCast]
    field_simp
    ring
  rw [he,Complex.ofReal_add,Complex.ofReal_intCast]
  simpa using G.period.int_mul (n+m*(Gauss.digit h : ℤ))
    ((G.phase x + m*Gauss.step h : ℝ) : ℂ)

theorem output_lattice (x : ℝ) (n m : ℤ) :
    G.A (x+n*h+↑(m+1 : ℤ)) * N ((G.phase x + m*Gauss.step h : ℝ) : ℂ) =
      G.A (x+n*h+m) := by
  rw [← G.phase_eq x n m,Int.cast_add,Int.cast_one,← add_assoc,G.output]

theorem down_orbit (x : ℝ) (v : Vec) : Orbit (Gauss.step h) (G.phase x) N (G.down x v) := by
  intro m
  apply mulVec_injective_of_det_ne_zero (G.unit (x+↑(m+1 : ℤ))).ne_zero
  have hx := G.output_lattice x 0 m
  simp only [Int.cast_zero,zero_mul,add_zero] at hx
  rw [G.down_eq,mulVec_mulVec,hx,G.down_eq]

theorem cancel (hw : Orbit (Gauss.step h) (G.phase x) N w) (n m : ℤ) :
    G.A (x+n*h+m) *ᵥ w m = G.A (x+n*h) *ᵥ w 0 := by
  let f : ℤ → Vec := fun j => G.A (x+n*h+j) *ᵥ w j
  have hp : Function.Periodic f 1 := by
    intro j
    dsimp only [f]
    rw [hw,mulVec_mulVec,G.output_lattice]
  have he : f m = f 0 := by simpa using hp.int_mul m 0
  simpa [f] using he

theorem lattice (hw : Orbit (Gauss.step h) (G.phase x) N w) (n m : ℤ) :
    G.up x (w 0) n = G.ε^n • (G.A (x+n*h+m) *ᵥ w m) := by
  rw [G.cancel hw,up]

theorem lattice_inverse (hm : SL M) (hu : Orbit h x M u) (n m : ℤ) :
    G.down x (u 0) m = G.ε^n • ((G.A (x+n*h+m))⁻¹ *ᵥ u n) := by
  have he : G.up x (G.down x (u 0) 0) 0 = u 0 := by
    rw [up,zpow_zero,one_smul,Int.cast_zero,zero_mul,add_zero]
    simpa using G.down_eq x (u 0) 0
  have h₁ := G.lattice (G.down_orbit x (u 0)) n m
  rw [Orbit.unique hm (G.up_orbit _ _) hu he] at h₁
  have h₂ : G.ε^n * G.ε^n = 1 := by rw [← mul_zpow,G.sign,_root_.one_zpow]
  conv_rhs => rw [h₁,mulVec_smul,smul_smul,h₂,one_smul,mulVec_mulVec,
    nonsing_inv_mul _ (G.unit _),one_mulVec]

end Grid

end CriticalAMO.Monodromy
