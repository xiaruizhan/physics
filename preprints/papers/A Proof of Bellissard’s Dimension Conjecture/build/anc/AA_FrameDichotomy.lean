module

public import AA_FrameSolution

/-! # An elementary dichotomy for a rank-two bundle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open Matrix Tangent FrameSection Problem Filter Topology Bornology
open scoped Matrix.Norms.Elementwise

def wedge (x y : Col) := x 0 * y 1 - x 1 * y 0

theorem wedge_change (B : Mat) (x y : Col) :
    wedge (B *ᵥ x) (B *ᵥ y) = B.det * wedge x y := by
  simp only [wedge, mulVec,dotProduct,Fin.sum_univ_two,det_fin_two]
  ring

variable {a : Atlas} {v w : ℂ → Col} {c d : Col}

def VolumeFrame (a : Atlas) : Prop := ∀ z, ∀ᶠ w in 𝓝 z, (a.B z w).det = 1

theorem end_tendsto (hv : EndValue v c) : Tendsto v (cocompact ℂ) (𝓝 c) := by
  obtain ⟨f,hf,he,hh⟩ := hv
  rw [← Metric.cobounded_eq_cocompact,← he]
  apply (hf.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  filter_upwards [tendsto_inv₀_cobounded'.eventually hh] with z hz
  simpa using hz.symm

theorem wedge_differentiable (ha : VolumeFrame a) (hv : Regular a v) (hw : Regular a w) :
    Differentiable ℂ (fun z => wedge (v z) (w z)) := by
  intro z
  have hx := differentiableAt_pi.mp (hv z).differentiableAt
  have hy := differentiableAt_pi.mp (hw z).differentiableAt
  apply (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).congr_of_eventuallyEq
  filter_upwards [ha z] with t ht
  exact (show wedge (a.B z t *ᵥ v t) (a.B z t *ᵥ w t) = wedge (v t) (w t) by
    rw [wedge_change,ht,one_mul]).symm

theorem wedge_eq (ha : VolumeFrame a) (hv : Regular a v) (hw : Regular a w)
    (hc : EndValue v c) (hd : EndValue w d) (z : ℂ) :
    wedge (v z) (w z) = wedge c d := by
  have hx := tendsto_pi_nhds.mp (end_tendsto hc)
  have hy := tendsto_pi_nhds.mp (end_tendsto hd)
  exact (wedge_differentiable ha hv hw).apply_eq_of_tendsto_cocompact z
    (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0)))

def Framed (a : Atlas) : Prop :=
  ∃ v w : ℂ → Col, Regular a v ∧ Regular a w ∧ EndValue v ![1,0] ∧
    EndValue w ![0,1] ∧ ∀ z, wedge (v z) (w z) = 1

def HasVanishingSection (a : Atlas) : Prop :=
  ∃ v : ℂ → Col, ∃ n : ℕ, Regular a v ∧ (∀ z, v z ≠ 0) ∧
    1 ≤ n ∧ OrderAtInfinity v n

theorem dichotomy {p : Problem} (ha : VolumeFrame a) (had : p.Adapts a) :
    HasVanishingSection a ∨ Framed a := by
  rcases section_alternative had with h|h
  · exact .inl h
  obtain ⟨v,hv,hc⟩ := h ![1,0]
  obtain ⟨w,hw,hd⟩ := h ![0,1]
  refine .inr ⟨v,w,hv,hw,hc,hd,fun z => ?_⟩
  rw [wedge_eq ha hv hw hc hd z]
  simp [wedge]

end CriticalAMO.Frame
