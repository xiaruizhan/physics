module

public import AA_StabilityBasis

/-! # Correction by end coordinates at the reference parameter -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set Matrix SmoothCylinder RealUpper
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

structure Collar (h Y : ℝ) (M H : Family) : Prop where
  hol : ∀ z : ℂ, Y ≤ |z.im| → AnalyticAt ℂ H z
  det : ∀ z : ℂ, Y ≤ |z.im| → (H z).det = 1
  move : ∀ z : ℂ, Y ≤ |z.im| → H (z+h) = M z * H z

structure Solution (h : ℝ) (M H : Family) (σ : ℂ) (V : Family) : Prop where
  entire : Differentiable ℂ V
  move : ∀ z : ℂ, V (z+h) = σ • (M z * V z)
  bounded : BoundedEnds (change H V)

structure Reference (h Y : ℝ) (M H A : Family) : Prop where
  collar : Collar h Y M H
  sol : Solution h M H 1 A
  det : ∀ z : ℂ, (A z).det = 1

variable {h Y : ℝ} {σ : ℂ} {M H A V N G : Family}

theorem Solution.period (a : Solution h M H σ V) (c : Collar h Y M H) (z : ℂ)
    (hz : Y ≤ |z.im|) : change H V (z+h) = σ • change H V z :=
  change_shift (c.det _ hz) (c.det _ (by simpa using hz)) (c.move _ hz) (a.move _)

def horizontal (h : ℝ) (A N : Family) (z : ℂ) := adj (A (z+h)) * N z * A z
def vertical (A H G : Family) (z : ℂ) := change A H z * adj (G z) * A z

namespace Reference

variable (a : Reference h Y M H A)
include a

theorem horiz (z : ℂ) : horizontal h A M z = 1 := by
  have ht := a.sol.move z
  rw [one_smul] at ht
  rw [horizontal,mul_assoc,← ht,adj_left (a.det _)]

theorem vert (z : ℂ) (hz : Y ≤ |z.im|) : vertical A H H z = 1 := by
  rw [vertical,change,mul_assoc _ (H z) _,adj_right (a.collar.det _ hz),mul_one,adj_left (a.det _)]

theorem cancel (V G : Family) (z : ℂ) :
    vertical A H G z * change A V z = change A H z * change G V z := by
  unfold vertical change
  rw [mul_assoc _ (A z),← mul_assoc (A z),adj_right (a.det _),one_mul,mul_assoc]

theorem bounded : BoundedEnds (change A H) := by
  obtain ⟨R,B,hB⟩ := a.sol.bounded.reverse
  refine ⟨max R Y,B,fun z hz => ?_⟩
  have hm := a.collar.det z (max_le_iff.mp hz).2
  have he : adj (change H A z) = change A H z := by
    have hu : (change H A z).det = 1 := by
      rw [change,adj_inv hm,det_mul,det_nonsing_inv,hm,a.det]; simp
    calc
      _ = adj (change H A z) * (change H A z * change A H z) := by
        unfold change
        rw [mul_assoc (adj (H z)) (A z),← mul_assoc (A z),adj_right (a.det _),
          one_mul,adj_left hm,mul_one]
      _ = _ := by rw [← mul_assoc,adj_left hu,one_mul]
  rw [← he]
  exact hB _ (max_le_iff.mp hz).1

theorem relative (c : Collar h Y N G) (v : Solution h N G σ V) :
    Relative h Y (horizontal h A N) (vertical A H G) σ (change A V) := by
  refine ⟨fun z => (change_hol (a.sol.entire.analyticAt z) (v.entire.analyticAt z)).differentiableAt,
    ?_,?_,?_,?_⟩
  · intro z
    rw [horizontal,change,change,v.move,mul_smul_comm,mul_assoc _ (A z),
      ← mul_assoc (A z),adj_right (a.det _),one_mul,mul_assoc]
  · intro z hz
    simp only [a.cancel]
    exact analytic_matrix_mul (change_hol (a.sol.entire.analyticAt z) (a.collar.hol _ hz))
      (change_hol (c.hol _ hz) (v.entire.analyticAt z))
  · intro z hz
    have h := change_shift (a.det z) (a.det (z+h))
      (show A (z+h) = M z * A z by simpa using a.sol.move z)
      (show H (z+h) = (1:ℂ) • (M z * H z) by simpa using a.collar.move z hz)
    rw [a.cancel,a.cancel,h,one_smul,v.period c z hz,mul_smul_comm]
  simp only [a.cancel]
  exact a.bounded.mul v.bounded

end Reference
end CriticalAMO.Stability
