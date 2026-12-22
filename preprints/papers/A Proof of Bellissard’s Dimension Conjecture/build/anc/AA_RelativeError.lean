module

public import AA_StabilityRim
public import AA_AntiDecayOrdinary

/-! # Two comparisons in coordinates of a fixed ordinary frame -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set Matrix
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

abbrev Family := ℂ → Mat
variable {h Y r d m b : ℝ} {T S R P X W : Family} {σ : ℂ}

/-- X is the solution in the coordinates of the reference frame, R X its
corrected version on the ends. Positive solutions will be normalized at 0. -/
structure Relative (h Y : ℝ) (T R : Family) (σ : ℂ) (X : Family) : Prop where
  entire : Differentiable ℂ X
  move : ∀ z : ℂ, X (z+h) = σ • (T z * X z)
  hol : ∀ z : ℂ, Y ≤ |z.im| → AnalyticAt ℂ (fun w => R w * X w) z
  period : ∀ z : ℂ, Y ≤ |z.im| → R (z+h) * X (z+h) = σ • (R z * X z)
  bound : BoundedEnds (fun w => R w * X w)

theorem BoundedEnds.sub (a : BoundedEnds X) (b : BoundedEnds W) :
    BoundedEnds (X-W) := by
  obtain ⟨R,A,hA⟩ := a
  obtain ⟨S,B,hB⟩ := b
  refine ⟨max R S,A+B,fun z hz => (norm_sub_le _ _).trans ?_⟩
  exact add_le_add (hA _ (max_le_iff.mp hz).1) (hB _ (max_le_iff.mp hz).2)

theorem Relative.ends (a : Relative h Y T R σ X) (c : Relative h Y S P σ W)
    (hσ : ‖σ‖ = 1) :
    Ends h Y (fun z => R z * X z - P z * W z) := by
  refine ⟨fun z hz => (a.hol _ hz).sub (c.hol _ hz),?_,a.bound.sub c.bound⟩
  intro z hz i j
  rw [a.period _ hz,c.period _ hz,← smul_sub,Matrix.smul_apply,norm_smul,hσ,one_mul]

/-- Bound the error of subtracting two systems before changing coordinates. -/
theorem error {A B V U : Mat} (ha : ‖A-1‖ ≤ r) (hb : ‖A-B‖ ≤ d)
    (hv : ‖V-U‖ ≤ m) (hu : ‖U‖ ≤ b) :
    ‖(A*V-B*U)-(V-U)‖ ≤ 2*r*m + 2*d*b := by
  have ht {C D : Mat} {a b : ℝ} (hc : ‖C‖ ≤ a) (hd : ‖D‖ ≤ b) :
      ‖C * D‖ ≤ 2*a*b :=
    (AntiDecay.norm_product C D).trans (mul_le_mul (mul_le_mul_of_nonneg_left hc two_pos.le)
      hd (norm_nonneg _) (mul_nonneg two_pos.le ((norm_nonneg _).trans hc)))
  rw [show A*V-B*U-(V-U) = (A-1)*(V-U) + (A-B)*U by
    simp only [sub_mul,mul_sub,one_mul]; abel]
  exact (norm_add_le _ _).trans (add_le_add (ht ha hv) (ht hb hu))

def Close (h Y r d : ℝ) (T R S P : Family) : Prop :=
  (∀ z ∈ box h Y, ‖T z - 1‖ ≤ r ∧ ‖T z - S z‖ ≤ d) ∧
  ∀ z ∈ box h Y, Y ≤ |z.im| → ‖R z - 1‖ ≤ r ∧ ‖R z - P z‖ ≤ d

theorem Relative.compare (a : Relative h Y T R σ X) (c : Relative h Y S P σ W)
    (hh : 0 < h) (hy : 0 < Y) (hσ : ‖σ‖ = 1) (hn : σ = -1 ∨ X 0 = W 0)
    (hl : Close h Y r d T R S P)
    (hm : ∀ z ∈ box h Y, ‖(X-W) z‖ ≤ m) (hb : ∀ z ∈ box h Y, ‖W z‖ ≤ b) :
    Comparison h Y (X-W) (2*r*m + 2*d*b) := by
  have ht (z) (hz : z ∈ box h Y) :
      ‖(X-W) (z+h) - σ • (X-W) z‖ ≤ 2*r*m + 2*d*b := by
    rw [Pi.sub_apply,Pi.sub_apply,a.move,c.move,← smul_sub,← smul_sub,norm_smul,hσ,one_mul]
    exact error (hl.1 _ hz).1 (hl.1 _ hz).2 (hm z hz) (hb z hz)
  refine ⟨a.entire.sub c.entire,?_,?_,_,a.ends c hσ,?_⟩
  · have hz := ht _ (inside_box _ _ (core_inside hh Y (zero_core hh hy)))
    rw [zero_add] at hz
    rcases hn with hn|hn
    · simpa only [hn,neg_smul,one_smul,sub_neg_eq_add,add_comm] using hz
    · simpa only [Pi.sub_apply,hn,sub_self,smul_zero,sub_zero,zero_add] using hz
  · intro z hz _
    have he := (abs_norm_sub_norm_le ((X-W) (z+h)) (σ • (X-W) z)).trans (ht _ hz)
    rwa [norm_smul,hσ,one_mul] at he
  intro z hz he
  rw [norm_sub_rev]
  exact error (hl.2 z hz he).1 (hl.2 z hz he).2 (hm _ hz) (hb _ hz)

end CriticalAMO.Stability
