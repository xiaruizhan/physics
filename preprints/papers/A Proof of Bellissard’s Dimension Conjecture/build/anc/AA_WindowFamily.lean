module

public import AA_WindowDiff
public import AA_AntiDecaySample

/-! # Verified Galerkin family and scalar interpolation on a fixed parameter window -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin.Companion
open HalfShift HalfShift.Chart AntiDecay Set MeasureTheory

variable {h τ δ M : ℝ} {l y : ℂ} {S : Set Params} {j : Fin 2}

def cap (δ M : ℝ) := forcingCost*(4+M)^2/(δ/8)

theorem family (hS : IsOpen S) (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hδ : 0 < δ) (hw : ∀ w ∈ S, good h δ l w) (hm : ∀ w ∈ S, ‖w.1‖ ≤ M) (j : Fin 2) :
    Family h (δ/8) S (L h τ l) (g h τ l j) (fun _ => cap δ M / h) := by
  have hc := forcingCost_pos
  have h₁ (w) (h : w ∈ S) := Window.bounds (hw w h) hh (ht.abs_eq hh).le
  have h₂ (w) (h : w ∈ S) := (h₁ w h).forcing_L2 hh hs ht j
  have hl (w) (h : w ∈ S) := window_coercive hh ht (hw w h)
  refine ⟨hl,fun w h => (h₂ w h).1,?_,fun _ _ => by unfold cap; positivity,?_,?_⟩
  · intro w h'
    apply (h₂ w h').2.trans
    rw [cap,show δ/8*h*(forcingCost*(4+M)^2/(δ/8)/h) = forcingCost*(4+M)^2 by field_simp]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [hm w h']) _) hc.le) _
  · intro u hu v hv
    obtain ⟨B,hB⟩ := op_majorant (δ := δ) hh ht hv M
    exact weak_test (G := fun w => L h τ l w v) hS hh hu (fun w h => (hl w h).lp _ hv)
      (fun x w h => ((hw w h).line_diff hh ht v j x).1.differentiableWithinAt)
      (fun w h => hB (hw w h) (hm w h))
  intro u hu
  exact weak_test (G := g h τ l j) hS hh hu (fun w h => (h₂ w h).1)
    (fun x w h => ((hw w h).line_diff hh ht u j x).2.differentiableWithinAt)
    (fun w h => source_majorant hh hs ht (hw w h) (hm w h) j)

def rowCap (δ M : ℝ) := 8*poleCost*(1+M) + cap δ M

theorem sample {J : Type*} {p : J → Params} {f : J → ℂ → ℂ}
    (hS : IsOpen S) (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hδ : 0 < δ) (hw : ∀ w ∈ S, good h δ l w) (hm : ∀ w ∈ S, ‖w.1‖ ≤ M)
    (hp : ∀ i, p i ∈ S)
    (hr : ∀ i, ∃ u, Regularized h τ (b h l (p i)) (E h l (p i)) (f i) u j)
    (hy : |y.im-τ| ≤ h/4) :
    ∃ F : Params → ℂ, (∀ w ∈ S, h * ‖F w‖ ≤ rowCap δ M) ∧
      (∀ i, F (p i) = f i y) ∧ ∀ γ : ℂ → Params, Differentiable ℂ γ →
      AnalyticOnNhd ℂ (F ∘ γ) (γ ⁻¹' S) := by
  choose v hv using hr
  have hv' (i) : v i ∈ space h := (hv i).strip
  have he (i) : L h τ l (p i) (v i) = g h τ l j (p i) := funext (hv i).solve
  obtain ⟨F,hF,hF',ha⟩ := (family hS hh hs ht hδ hw hm j).curves hS continuousOn_const
    hp hv' he (w := y - pt 0 τ) (by simpa using hy)
  let d := fun w => polarPart h τ (b h l w) (E h l w) j y
  refine ⟨fun w => d w + F w,?_,?_,?_⟩
  · intro w hw'
    have h₀ : ‖d w‖ ≤ (8*poleCost/h)*(1+M) :=
      (window_polar_sample (hw w hw') hh ht hy j).trans
        (mul_le_mul_of_nonneg_left (by linarith [hm w hw']) (by have := poleCost_pos; positivity))
    apply (mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add h₀ (hF w hw'))) hh.le).trans_eq
    rw [rowCap]
    field_simp
  · intro i
    dsimp only
    rw [hF']
    exact (hv i).value y hy
  intro γ hγ
  have hd : DifferentiableOn ℂ (d ∘ γ) (γ ⁻¹' S) :=
    fun z hz => (((hw _ hz).polar_diff hh τ j y).comp z (hγ z)).differentiableWithinAt
  exact (hd.analyticOnNhd (hS.preimage hγ.continuous)).add (ha γ hγ)

end CriticalAMO.Galerkin.Companion
