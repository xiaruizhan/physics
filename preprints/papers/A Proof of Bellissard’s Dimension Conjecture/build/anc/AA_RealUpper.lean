module

public import AA_ReflectedSeam

/-! # A real unimodular gauge for the actual Laurent upper-end solution -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealUpper
open Matrix GaussianEnd ConePositive Tangent SmoothCylinder
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.Elementwise

def C (k : ℝ) : Mat := !![1,I*k;I*k,1]
def base (k : ℝ) : Mat := !![r k + 1,I*k; I*k,r k + 1]

def raw (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :=
  LaurentEnd.transfer e s (I*k) (phase z)

def realTransfer (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :=
  (base k)⁻¹ * raw e s k z * base k

def adjust (k : ℝ) : Mat := !![-(base k).det,0;0,1]

def realFrame (k : ℝ) (U : ℂ → Mat) (z : ℂ) :=
  (base k)⁻¹ * U z * adjust k

theorem base_det (k : ℝ) : (base k).det = 2 * r k * (r k + 1 : ℂ) := by
  simp [base,det_fin_two]
  linear_combination -(r_sq k)

theorem base_unit (k : ℝ) : IsUnit (base k).det := by
  rw [base_det,isUnit_iff_ne_zero]
  exact_mod_cast (show 2 * r k * (r k + 1) ≠ 0 by have := r_pos k; positivity)

theorem base_real (k : ℝ) : C k * (base k).map (starRingEnd ℂ) = (r k : ℂ) • base k := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,base,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals first | ring1 | linear_combination -(r_sq k)

theorem phase_conj (z : ℂ) : conj (phase (conj z)) = (phase z)⁻¹ := by
  have h₂ : conj (2:ℂ) = 2 := by rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]
  simp [phase,← Complex.exp_conj,Complex.exp_neg,h₂]

variable {e k : ℝ} {s : ℂ} {U : ℂ → Mat}

def Surface (e : ℝ) (s : ℂ) (k : ℝ) : Prop :=
  e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0

theorem raw_real (hs : ‖s‖ = 1) (he : Surface e s k) (z : ℂ) :
    raw e s k z * C k = C k * (raw e s k (conj z)).map (starRingEnd ℂ) := by
  have hs' : s ≠ 0 := norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)
  have h1 : s * conj s = 1 := by rw [Complex.mul_conj', hs]; simp
  have h2 : e*(I*(k:ℂ)) + (1-(I*k)^2)*(s-conj s) = 0 := by
    apply mul_left_cancel₀ hs'
    unfold Surface at he
    linear_combination he - (1-(I*k)^2) * h1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0,Matrix.mul_apply,
      Fin.sum_univ_two,phase_conj]
  all_goals first | linear_combination h2 | linear_combination -h2 | ring

theorem base_transfer (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :
    base k * realTransfer e s k z = raw e s k z * base k := by
  rw [realTransfer,← mul_assoc,← mul_assoc,mul_nonsing_inv _ (base_unit k),one_mul]

theorem periodic (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :
    realTransfer e s k (z+1) = realTransfer e s k z := by
  simp only [realTransfer,raw,phase_unit]

theorem real (hs : ‖s‖ = 1) (he : Surface e s k) (z : ℂ) :
    (realTransfer e s k (conj z)).map (starRingEnd ℂ) = realTransfer e s k z := by
  have h := congrArg (fun A : Mat => C k * A.map (starRingEnd ℂ))
    (base_transfer e s k (conj z))
  simp only [Matrix.map_mul] at h
  rw [← mul_assoc,base_real,← mul_assoc,← raw_real hs he,mul_assoc,base_real,
    smul_mul_assoc,mul_smul_comm,← base_transfer] at h
  have hn : (r k : ℂ) ≠ 0 := by exact_mod_cast (r_pos k).ne'
  have h' := smul_right_injective Mat hn h
  have h'' := congrArg (fun A : Mat => (base k)⁻¹ * A) h'
  simpa only [← mul_assoc,Matrix.nonsing_inv_mul _ (base_unit k),one_mul] using h''

theorem raw_entire (e : ℝ) (s : ℂ) (k : ℝ) : Differentiable ℂ (raw e s k) := by
  have hp : Differentiable ℂ phase := by unfold phase; fun_prop
  have hi : Differentiable ℂ (fun z => (phase z)⁻¹) := fun z => (hp z).inv (phase_ne z)
  apply entire_iff.mpr
  intro i j
  simp only [raw,LaurentEnd.transfer,ConePairing.laurent,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,id_eq]
  exact ((differentiable_const _).sub (hp.mul (differentiable_const _))).sub
    (hi.mul (differentiable_const _))

theorem entire (e : ℝ) (s : ℂ) (k : ℝ) : Differentiable ℂ (realTransfer e s k) :=
  entire_mul (entire_mul (differentiable_const _) (raw_entire e s k)) (differentiable_const _)

variable {h R : ℝ}

theorem analytic_matrix_mul {F G : ℂ → Mat} {z : ℂ}
    (hf : AnalyticAt ℂ F z) (hg : AnalyticAt ℂ G z) :
    AnalyticAt ℂ (fun w => F w * G w) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with y hy hy'
  have hf' := differentiableAt_pi.mp hy.differentiableAt
  have hg' := differentiableAt_pi.mp hy'.differentiableAt
  apply differentiableAt_pi.mpr
  intro i
  apply differentiableAt_pi.mpr
  intro j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact (((differentiableAt_pi.mp (hf' i)) 0).mul ((differentiableAt_pi.mp (hg' 0)) j)).add
    (((differentiableAt_pi.mp (hf' i)) 1).mul ((differentiableAt_pi.mp (hg' 1)) j))

theorem det_frame (hu : OnUpper e s (I*k) h R U) (z : ℂ) (hz : R ≤ z.im) :
    (realFrame k U z).det = 1 := by
  have he : (adjust k).det = -(base k).det := by simp [adjust,det_fin_two]
  rw [realFrame,det_mul,det_mul,he,hu.det z hz,det_nonsing_inv,Ring.inverse_eq_inv]
  have hn := (base_unit k).ne_zero
  field_simp

theorem upper_adjusted (hu : OnUpper e s (I*k) h R U) :
    Reflected.Upper h R (realTransfer e s k) (realFrame k U) := by
  intro z hz
  refine ⟨?_,det_frame hu z hz,?_,?_⟩
  · have hc : AnalyticAt ℂ U z :=
      AnalyticAt.pi (f := fun i w => U w i) fun i =>
        AnalyticAt.pi (f := fun j w => U w i j) (hu.analytic z hz i)
    exact analytic_matrix_mul (analytic_matrix_mul analyticAt_const hc) analyticAt_const
  · change (base k)⁻¹ * U (z+h) * adjust k =
      ((base k)⁻¹ * raw e s k z * base k) * ((base k)⁻¹ * U z * adjust k)
    rw [hu.input z hz, Matrix.mul_assoc _ (base k)]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (base k), Matrix.mul_nonsing_inv _ (base_unit k),one_mul]
    rfl
  · let P : Mat := !![-project h z,0;0,-1/project h z]
    have hc : P * adjust k = adjust k * P := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [P,adjust,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
    change (base k)⁻¹ * U (z+1) * adjust k = (base k)⁻¹ * U z * adjust k * P
    have ht : U (z+1) = U z * P := hu.twist z hz
    rw [ht]
    simp only [mul_assoc, hc]

theorem actual_upper (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) :
    ∃ U, Nonempty (Sealed h (realTransfer e s k) U (Reflected.mirror U)) ∧
      ∃ R, Reflected.Upper h R (realTransfer e s k) U := by
  obtain ⟨F,R,_,hu⟩ := upper_solution (e := e) (s := s) (t := I*k) hd he
  have hx := upper_adjusted hu
  obtain ⟨D,_⟩ := Reflected.normalized_fields hh (entire e s k) (periodic e s k) (real hs he) hx
  exact ⟨_,⟨D⟩,R,hx⟩

end CriticalAMO.RealUpper
