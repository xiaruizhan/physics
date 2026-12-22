module

public import AA_CylinderDescent

/-! # The anti-periodic alternative on the logarithmic cover (U38)

Lifting the second chart gives an entire fundamental solution with
negative input sign and an explicit, real-energy Harper output.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Filter Matrix FrameSection
open FrameSection.Translation (first second columns harperMatrix)
open FrameWronskian (reflect)
open Tangent (Mat)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise Real

variable {h r R : ℝ} {M : ℂ → Mat}

def half (h : ℝ) (z : ℂ) := Complex.exp (z * (π * Complex.I) / h)

theorem half_ne (h : ℝ) (z : ℂ) : half h z ≠ 0 := Complex.exp_ne_zero _

theorem half_analytic (h : ℝ) (z : ℂ) : AnalyticAt ℂ (half h) z := by
  unfold half
  apply AnalyticAt.cexp'
  fun_prop

theorem half_sq (h : ℝ) (z : ℂ) : half h z ^ 2 = project h z := by
  rw [half, sq, ← Complex.exp_add, project_exp]
  congr 1
  ring

theorem half_shift (hh : h ≠ 0) (z : ℂ) : half h (z+h) = -half h z := by
  rw [half, half, add_mul, add_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hh),
    Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

theorem half_unit (h : ℝ) (z : ℂ) : half h (z+1) = half h 1 * half h z := by
  rw [half, half, half, add_mul, add_div, Complex.exp_add, mul_comm]

theorem half_conj (h : ℝ) (z : ℂ) : half h (conj z) = reflect (half h z) := by
  rw [half, reflect, half, ← Complex.exp_conj, ← Complex.exp_neg]
  simp [neg_div]

structure AntiSolution (h : ℝ) (M : ℂ → Mat) (B : ℂ → Mat) (E : ℝ) (D : ℂ) : Prop where
  entire : ∀ z, AnalyticAt ℂ B z
  det_ne : D ≠ 0
  det : ∀ z, (B z).det = D
  real : ∀ z, (B (conj z)).map (starRingEnd ℂ) = B z
  input : ∀ z, B (z+h) = -M z * B z
  output : ∀ z, B (z+1) = B z * harperMatrix E (half h 1) (project h z)

namespace Frame.Normalized

variable {F : Frame h M} (N : F.Normalized r R) {u : ℂ → Vec} {E : ℝ} {D : ℂ}

def liftAnti (u : ℂ → Vec) (z : ℂ) : Mat :=
  F.E z * N.translation.antiFrame (half h 1) u (half h z)

include N in
/-- The cover never hits the two caps' centres. Holomorphicity in
punctured charts therefore suffices, even for the backward column. -/
theorem pullback_punctured (v : ℂ → Vec)
    (hv : ∀ t, t ≠ 0 → AnalyticAt ℂ (fun w => (F.capped r R).B t w *ᵥ v w) t)
    (z : ℂ) : AnalyticAt ℂ (F.pullback v) z := by
  obtain ⟨Q,hq,-,he⟩ := N.compare (project_analytic h z) analyticAt_id
    (Eventually.of_forall fun _ => rfl)
  apply (analytic_mulVec hq ((hv _ (project_ne h z)).fun_comp
    (f := project h) (project_analytic h z))).congr
  filter_upwards [he] with w hw
  rw [Frame.pullback, show F.E w = _ from hw, mulVec_mulVec]

private theorem columns_map (L : Mat) (x y : Vec) :
    L * columns x y = columns (L *ᵥ x) (L *ᵥ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem liftAnti_eq (u : ℂ → Vec) (z : ℂ) :
    N.liftAnti u z = columns (half h z • F.pullback u z)
      (half h z • F.pullback (fun w => (half h 1)⁻¹ • N.translation.back u w) z) := by
  rw [liftAnti, Translation.antiFrame, columns_map, first, second,
    half_sq, Frame.pullback, Frame.pullback, mulVec_smul, mulVec_smul, mulVec_smul,
    smul_smul, div_eq_mul_inv]

variable (P : N.translation.AntiFramed (half h 1) u E D)
include P

theorem liftAnti_analytic (z : ℂ) : AnalyticAt ℂ (N.liftAnti u) z := by
  have h₁ := (half_analytic h z).smul
    (N.pullback_punctured u (fun t ht => (P.local_hol t ht).1) z)
  have h₂ := (half_analytic h z).smul
    (N.pullback_punctured (fun w => (half h 1)⁻¹ • N.translation.back u w)
      (fun t ht => (P.local_hol t ht).2) z)
  apply AnalyticAt.pi (f := fun i w => N.liftAnti u w i)
  intro i
  apply AnalyticAt.pi (f := fun j w => N.liftAnti u w i j)
  intro j
  have h₁' (k : Fin 2) :=
    ((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).analyticAt _).fun_comp h₁
  have h₂' (k : Fin 2) :=
    ((ContinuousLinearMap.proj k : Vec →L[ℂ] ℂ).analyticAt _).fun_comp h₂
  fin_cases i <;> fin_cases j <;> simp only [N.liftAnti_eq, columns]
  exacts [h₁' 0, h₂' 0, h₁' 1, h₂' 1]

theorem liftAnti_real (z : ℂ) :
    (N.liftAnti u (conj z)).map (starRingEnd ℂ) = N.liftAnti u z := by
  have he := P.real _ (half_ne h z)
  rw [half_sq, ← half_conj] at he
  have hx : star (F.E (conj z) *ᵥ first u (half h (conj z))) =
      F.E z *ᵥ first u (half h z) := by
    rw [← N.E_J, show F.J (project h z) (first u (half h (conj z))) = _ from he.1]
  have hy : star (F.E (conj z) *ᵥ N.translation.second (half h 1) u (half h (conj z))) =
      F.E z *ᵥ N.translation.second (half h 1) u (half h z) := by
    rw [← N.E_J, show F.J (project h z) _ = _ from he.2]
  rw [liftAnti,liftAnti,Translation.antiFrame,Translation.antiFrame,columns_map,
    columns_map,← hx,← hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columns]

theorem anti_solution : AntiSolution h M (N.liftAnti u) E D where
  entire := N.liftAnti_analytic P
  det_ne := P.det_ne
  det z := by rw [liftAnti,det_mul,F.unimodular,one_mul,P.det _ (half_ne _ _)]
  real := N.liftAnti_real P
  input z := by
    rw [liftAnti,liftAnti,F.shift,half_shift N.freq,P.anti,mul_neg,neg_mul,mul_assoc]
  output z := by
    have he := P.monodromy _ (half_ne h z)
    rw [half_sq, ← half_unit] at he
    rw [liftAnti,liftAnti,mul_assoc,← he,← mul_assoc]
    rw [show F.E z * N.translation.L (project h z) = F.E (z+1) from N.E_L z]

omit P in
include N in
/-- On the original chart keep the global sections. In the other
case the anti-periodic matrix is now an entire solution on the cover,
with the sign and the phase of its Harper multiplier determined. -/
theorem lifted_alternative :
    CriticalAMO.Frame.Framed (F.capped r R) ∨ ∃ B E D, AntiSolution h M B E D := by
  rcases N.alternative (half_sq h 1) with h|⟨u,E,D,P⟩
  · exact .inl h
  · exact .inr ⟨_,E,D,N.anti_solution P⟩

end Frame.Normalized
end CriticalAMO.SmoothCylinder
