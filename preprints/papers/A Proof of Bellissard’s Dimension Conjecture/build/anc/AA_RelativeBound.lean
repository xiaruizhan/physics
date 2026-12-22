module

public import AA_RelativeError

/-! # Absorbing the common perturbation of the two coefficients -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Set
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

variable {h Y : ℝ}

theorem relative_bound (hh : 0 < h) (hy : 0 < Y) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ {T S R P X W : Family} {σ : ℂ} {d b : ℝ},
      Relative h Y T R σ X → Relative h Y S P σ W →
      ‖σ‖ = 1 → (σ = -1 ∨ X 0 = W 0) → Close h Y r d T R S P →
      (∀ z ∈ box h Y, ‖W z‖ ≤ b) →
      ∀ z ∈ box h Y, ‖(X-W) z‖ ≤ K*d*b := by
  obtain ⟨B,hB,he⟩ := estimate hh hy
  refine ⟨1/(4*B),4*B,by positivity,by positivity,?_⟩
  intro T S R P X W σ d b a c hσ hn hl hb z hz
  have hc := (a.entire.sub c.entire).continuous
  obtain ⟨w,hw,hm⟩ := (compact_box h Y).exists_isMaxOn ⟨z,hz⟩ hc.norm.continuousOn
  apply (show ‖(X-W) z‖ ≤ ‖(X-W) w‖ from hm hz).trans
  have ht := he _ _ (a.compare c hh hy hσ hn hl (m := ‖(X-W) w‖)
    (fun _ hv => hm hv) hb) w hw
  rw [mul_add,← mul_assoc,show B * (2*(1/(4*B))) = 1/2 by field_simp; norm_num] at ht
  linarith

end CriticalAMO.Stability
