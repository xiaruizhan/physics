module

public import AA_RelativeError

/-! # The adjugate coordinates of an ordinary frame -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set Matrix SmoothCylinder RealUpper
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {h Y : ℝ} {σ : ℂ} {M H A V N G : Family}

def adj (A : Mat) := adjugate A

theorem adj_left {A : Mat} (ha : A.det = 1) : adj A * A = 1 := by
  rw [adj,adjugate_mul,ha,one_smul]

theorem adj_right {A : Mat} (ha : A.det = 1) : A * adj A = 1 := by
  rw [adj,mul_adjugate,ha,one_smul]

theorem adj_inv {A : Mat} (ha : A.det = 1) : adj A = A⁻¹ := by
  simp [Matrix.inv_def,ha,adj]

theorem adj_norm (A : Mat) : ‖adj A‖ ≤ ‖A‖ := by
  rw [Matrix.norm_le_iff (norm_nonneg _)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj,adjugate_fin_two] <;>
    exact Matrix.norm_apply_le_norm _

theorem adj_dist (A B : Mat) : ‖adj A - adj B‖ ≤ ‖A-B‖ := by
  rw [show adj A - adj B = adj (A-B) by
    ext i j; fin_cases i <;> fin_cases j <;> simp [adj,adjugate_fin_two] <;> ring]
  exact adj_norm _

theorem adj_analytic {z : ℂ} (ha : AnalyticAt ℂ A z) :
    AnalyticAt ℂ (fun w => adj (A w)) z := by
  have hs (i j) := (analyticAt_pi_iff (f := fun j t => A t i j)).mp
      ((analyticAt_pi_iff (f := fun i t => A t i)).mp ha i) j
  apply AnalyticAt.pi (f := fun i w => adj (A w) i)
  intro i
  apply AnalyticAt.pi (f := fun j w => adj (A w) i j)
  intro j
  fin_cases i <;> fin_cases j <;> simp [adj,adjugate_fin_two]
  exacts [hs 1 1, (hs 0 1).neg, (hs 1 0).neg, hs 0 0]

theorem BoundedEnds.mul (a : BoundedEnds A) (b : BoundedEnds V) :
    BoundedEnds (fun z => A z * V z) := by
  obtain ⟨R,C,hC⟩ := a
  obtain ⟨S,D,hD⟩ := b
  refine ⟨max R S,2*C*D,fun z hz => (AntiDecay.norm_product _ _).trans ?_⟩
  have ht := hC z (max_le_iff.mp hz).1
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht two_pos.le)
    (hD _ (max_le_iff.mp hz).2) (norm_nonneg _)
    (mul_nonneg two_pos.le ((norm_nonneg _).trans ht))

theorem BoundedEnds.reverse (a : BoundedEnds A) :
    BoundedEnds (fun z => adj (A z)) := by
  obtain ⟨R,C,hC⟩ := a
  exact ⟨R,C,fun z hz => (adj_norm _).trans (hC _ hz)⟩

def change (A V : Family) (z : ℂ) := adj (A z) * V z

theorem change_hol {z : ℂ} (ha : AnalyticAt ℂ A z) (hv : AnalyticAt ℂ V z) :
    AnalyticAt ℂ (change A V) z := analytic_matrix_mul (adj_analytic ha) hv

theorem change_shift {z : ℂ} (hd : (A z).det = 1) (he : (A (z+h)).det = 1)
    (ha : A (z+h) = M z * A z) (hv : V (z+h) = σ • (M z * V z)) :
    change A V (z+h) = σ • change A V z := by
  have hm : M z = A (z+h) * adj (A z) := by rw [ha,mul_assoc,adj_right hd,mul_one]
  rw [change,change,hv,mul_smul_comm,hm,← mul_assoc,← mul_assoc,adj_left he,one_mul]

end CriticalAMO.Stability
