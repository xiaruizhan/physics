module

public import AA_GalerkinMatrix

/-! # Simultaneous analytic extension from real weak equations

No smooth dependence on parameters is assumed of the exact solutions.
The forcing and the form need only be holomorphic when tested against
fixed functions.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open MeasureTheory Set

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
  {S : Set P} {h c : ℝ} {L : P → Operator} {g : P → Data} {B : P → ℝ}
  {J : Type*} {p : J → P} {v : J → Trial} {w : ℂ}

structure Family (h c : ℝ) (S : Set P) (L : P → Operator) (g : P → Data) (B : P → ℝ) : Prop where
  coercive : ∀ z ∈ S, Coercive h c (L z)
  lp : ∀ z ∈ S, MemLp (g z) 2
  size : ∀ z ∈ S, h * mass (g z) ≤ (c * h * B z)^2
  pos : ∀ z ∈ S, 0 ≤ B z
  lhs : ∀ u ∈ space h, ∀ v ∈ space h,
    DifferentiableOn ℂ (fun z => test (line u) (L z v)) S
  rhs : ∀ u ∈ space h, DifferentiableOn ℂ (fun z => test (line u) (g z)) S

theorem Family.samples (a : Family h c S L g B)
    (hp : ∀ j, p j ∈ S) (hv : ∀ j, v j ∈ space h) (he : ∀ j, L (p j) (v j) = g (p j))
    (hw : |w.im| ≤ h/4) (s : Finset J) :
    ∃ f : P → ℂ, DifferentiableOn ℂ f S ∧
      (∀ z ∈ S, ‖f z‖ ≤ B z) ∧ ∀ j ∈ s, f (p j) = v j w := by
  classical
  obtain ⟨b,hb,e,hm,hi,hs⟩ := choose_trials hv s
  let := hb.fintype
  obtain ⟨t,hd,ht⟩ := system (U := S) (A := fun z => tested (L z) e)
    (b := fun z i => test (line (e i)) (g z)) (fun i j => a.lhs _ (hm i) _ (hm j))
    (fun i => a.rhs _ (hm i)) (fun z hz => (a.coercive _ hz).injective hm hi)
  refine ⟨fun z => combine e (t z) w,?_,?_,fun j hj =>
    (a.coercive _ (hp j)).interpolation hm (a.lp _ (hp j)) (ht _ (hp j))
      (hv j) (hs j hj) (he j) hw⟩
  · simp only [combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ => (hd i).mul_const _
  intro z hz
  have H := a.coercive z hz
  have hc := H.margin
  have hh := H.step
  have hB := a.pos z hz
  have hle := (mul_le_mul_of_nonneg_left
    (H.control hm (a.lp z hz) (ht z hz) hw) hh.le).trans (a.size z hz)
  apply le_of_mul_le_mul_left _ (show 0 < c*h by positivity)
  apply le_of_sq_le_sq _ (by positivity : 0 ≤ c*h*B z)
  linarith only [hle]

theorem Family.curves (a : Family h c S L g B) (hS : IsOpen S) (hB : ContinuousOn B S)
    (hp : ∀ j, p j ∈ S) (hv : ∀ j, v j ∈ space h) (he : ∀ j, L (p j) (v j) = g (p j))
    (hw : |w.im| ≤ h/4) :
    ∃ f : P → ℂ, (∀ z ∈ S, ‖f z‖ ≤ B z) ∧ (∀ j, f (p j) = v j w) ∧
      ∀ γ : ℂ → P, Differentiable ℂ γ → AnalyticOnNhd ℂ (f ∘ γ) (γ ⁻¹' S) := by
  choose G hd hb heq using a.samples hp hv he hw
  obtain ⟨f,hf,he',hc⟩ := SampleLimit.interpolate hS hB hp hb heq
  refine ⟨f,hf,he',fun γ hγ => ?_⟩
  exact (hc γ hγ.continuous (fun i =>
    (hd i).comp hγ.differentiableOn (mapsTo_preimage _ _))).analyticOnNhd
      (hS.preimage hγ.continuous)

theorem Family.extend {U : Set ℂ} {A : ℂ → Operator} {D : ℂ → Data} {K : ℂ → ℝ}
    {q : J → ℂ} (a : Family h c U A D K) (hU : IsOpen U) (hK : ContinuousOn K U)
    (hq : ∀ j, q j ∈ U) (hv : ∀ j, v j ∈ space h) (he : ∀ j, A (q j) (v j) = D (q j))
    (hw : |w.im| ≤ h/4) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧ (∀ z ∈ U, ‖f z‖ ≤ K z) ∧ ∀ j, f (q j) = v j w :=
  SampleLimit.holomorphic hU hK hq (a.samples hq hv he hw)

end CriticalAMO.Galerkin
