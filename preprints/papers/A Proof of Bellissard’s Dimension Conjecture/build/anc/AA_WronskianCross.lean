module

public import AA_WronskianVector

/-! # From the scalar estimate (Q8) to the mixed finite-period response -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle
open Tangent (Jet Mat c0 p0 q0)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k f C K : ℝ} {s t : ℂ} {q : ℕ}

namespace Cycle
variable (c : Cycle S h e s k) (d : Cycle S h f t k)

def mixed : ℂ :=
  ∑ j, (d.A j * (N e s k (d.a j) * eval z c.jet (d.a j))).trace

def P (i j : ι) := c.WT d i j (F e s k (c.a i)) (F e s k (d.a j))

def B (i j : ι) := c.WT d i j (F e s k (c.a i)) (F f t k (d.a j))

theorem mixed_eq (hs : Surface e s k) (hq : 0 < q)
    (hz : c.AtPhase q I) (hw : d.AtPhase q (-I)) :
    c.mixed d = ∑ i, ∑ j, kernel (c.point i) (d.point j) *
      (c.W d i j ^ 2 - c.P d i j ^ 2) := by
  have hn (i j : ι) : d.a j ≠ c.a i := by
    intro hh
    have hu := (show (0:ℝ) < 2 / q by positivity).trans_le
      (c.orbit.separation d.orbit hq hz hw i j)
    simp [chord,point,hh] at hu
  unfold mixed
  simp only [← c.pairing_sum hs]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [c.off_diagonal hs _ (hn i j),← c.transport hs i]
  simp only [A,rank_transport (hs.det _) (hs.inv _).1,trace_rank,P,WT,col,W,point]
  ring

theorem profile (hc : 0 ≤ C)
    (hp : ∀ i j, ‖c.W d i j - c.P d i j‖ ≤ C * chord c.point d.point i j * (c.size i*d.size j))
    (hb : ∀ i j, ‖c.B d i j - c.P d i j‖ ≤ C * |e-f| * (c.size i*d.size j)) :
    Profile S h c.point d.point (fun i j => ‖c.W d i j‖) c.size d.size |e-f| C := by
  refine ⟨c.orbit,d.orbit,c.size_pos,d.size_pos,c.size_mass,d.size_mass,hc,c.W_le d,?_⟩
  intro i j
  have he : c.B d i j ^2 = c.W d (S i) (S j) ^2 := c.WT_step d i j
  have he' : ‖c.B d i j‖ = ‖c.W d (S i) (S j)‖ := by
    have hu := congrArg norm he
    simp only [norm_pow] at hu
    nlinarith [norm_nonneg (c.B d i j),norm_nonneg (c.W d (S i) (S j))]
  have h₁ := (norm_sub_norm_le _ _).trans (hp i j)
  have h₂ := norm_sub_norm_le (c.P d i j) (c.B d i j)
  rw [norm_sub_rev] at h₂
  linarith only [h₁,h₂.trans (hb i j),he']

theorem mixed_le (hs : Surface e s k)
    (ha : Arithmetic h q K) (hz : c.AtPhase q I) (hw : d.AtPhase q (-I))
    (hF : ∀ (a b : Circle), ‖F e s k a‖ ≤ C ∧
      ‖F e s k a - F e s k b‖ ≤ C*‖(a:ℂ)-(b:ℂ)‖ ∧
      ‖F f t k b - F e s k b‖ ≤ C*|e-f|)
    (hδ : 0 < |e-f|) (h₁ : |e-f| ≤ 1) :
    ‖c.mixed d‖ ≤ kernelCost (8*C*C) K * |e-f| * Real.log (32/|e-f|) := by
  have hc : 0 ≤ C := (norm_nonneg _).trans (hF 1 1).1
  have hh (i j : ι) (M : Mat) (r : ℝ) (hm : ‖M - F e s k (d.a j)‖ ≤ C*r) :
      ‖c.WT d i j (F e s k (c.a i)) M - c.P d i j‖ ≤
        8*C*C*r*(c.size i*d.size j) := by
    refine (c.WT_diff d i j _ _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (c.size_pos i) (d.size_pos j))
    rw [mul_assoc (8*C)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hF (c.a i) (d.a j)).1 (by norm_num)) hm
      (norm_nonneg _) (by positivity)
  have hp (i j : ι) : ‖c.W d i j - c.P d i j‖ ≤
      8*C*C*chord c.point d.point i j*(c.size i*d.size j) := by
    rw [← c.WT_diag d i j (hs.det _)]
    exact hh i j _ _ (hF _ _).2.1
  have hb (i j : ι) : ‖c.B d i j - c.P d i j‖ ≤ 8*C*C*|e-f| * (c.size i*d.size j) :=
    hh i j _ _ (hF (c.a i) _).2.2
  rw [c.mixed_eq d hs ha.pos hz hw]
  exact Q8 (c.profile d (by positivity) hp hb) ha hz hw (c.WT_step d) hp hb hδ h₁

end Cycle
end CriticalAMO.Wronskian
