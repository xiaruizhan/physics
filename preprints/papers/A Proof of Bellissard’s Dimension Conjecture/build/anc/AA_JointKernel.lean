module

public import AA_JointLaw
public import AA_TestExtension
public import AA_CycleLaw
public import AA_ConeLift

/-! # Recover a non-vanishing positive covariance and its unique tangent -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Joint
open MeasureTheory Matrix ConePairing
open ConeLimit (density density_bounded density_nonzero density_positive integral_pair integral_weighted)
open ConePositive (Positive)
open Tangent (c0 p0 q0 horizontal vertical)

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [TopologicalSpace.MetrizableSpace α] [BorelSpace α] [CompactSpace α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  {T : α → α} {M N W : α → Mat} {k : ℝ} {u v : β → ℝ}

/-- Disintegration carries the two classes of continuous moment equations
to the full Borel transport identity and vanishing Laurent response. -/
theorem decode (hw : Attained k u v T M N W)
    (hu : Measurable u) (hv : Measurable v) (hn : ∀ y, u y ^ 2 + v y ^ 2 = 1)
    (hT : Continuous T) (hM : Density M) (hN : Density N) (hW : Density W) :
    ∃ (μ : Measure α) (_ : IsProbabilityMeasure μ) (A : α → Mat),
      Density A ∧ Covariant T M N μ A ∧ (∀ᵐ x ∂μ, Positive k (A x)) ∧
      ¬ A =ᵐ[μ] 0 ∧ (∫ x, (A x * (N x * W x)).trace ∂μ) = 0 := by
  obtain ⟨ρ, hρ⟩ := hw
  let ν := (ρ : Measure (α × β))
  have hA := density_bounded ν k hu hv hn
  refine ⟨ν.fst, inferInstance, density ν k u v, hA, ?_,
    .of_forall (density_positive ν k hu hv hn), density_nonzero ν k hu hv hn, ?_⟩
  · apply covariant_of_continuous hT hM hN hA
    intro f hf C
    have hC : Density (fun _ : α => C) := fun _ _ => Test.const _
    let g : C(α, ℂ) := ⟨f,hf⟩
    have ht : Test f := ⟨hf.measurable, ‖g‖, g.norm_coe_le_norm⟩
    have hl := integral_weighted ν k hu hv hn (ht.comp hT.measurable) ((hN.mul hC).mul hM)
    have hr := integral_weighted ν k hu hv hn ht hC
    refine Eq.trans ?_ (hl.trans ((hρ.transport g C).trans hr.symm))
    apply integral_congr_ae
    filter_upwards with x
    simp only [conj, Matrix.mul_assoc]
    rw [trace_mul_comm (M x)]
    simp only [Matrix.mul_assoc]
  · exact (integral_pair ν k hu hv hn (hN.mul hW)).trans hρ.pairing

open ConeLift (u v hu hv unit)
open ConeBridge (Base eval)

theorem unique_slope {z : α → ℂ} {e s t η : ℂ}
    (b : Base z T η (c0 e s t) (p0 t) (q0 t) N) (hT : Continuous T)
    (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t+(1-t^2)*(s^2-1) = 0) {r₁ r₂ : ℂ}
    (ha : Attained k ConeLift.u ConeLift.v T (laurent z (c0 e s t) (p0 t) (q0 t)) N
      (eval z (r₁ • horizontal e s t + vertical e s t)))
    (hb : Attained k ConeLift.u ConeLift.v T (laurent z (c0 e s t) (p0 t) (q0 t)) N
      (eval z (r₂ • horizontal e s t + vertical e s t))) :
    r₁ = r₂ := by
  obtain ⟨μ, _, A, hA, ca, pa, na, h₁⟩ :=
    decode ha hu hv unit hT (b.dense _ _ _) b.hN (b.eval _)
  obtain ⟨ν, _, B, hB, cb, pb, nb, h₂⟩ :=
    decode hb hu hv unit hT (b.dense _ _ _) b.hN (b.eval _)
  exact Periodic.positive_slope_unique (r₁ := r₁) (r₂ := r₂)
    b hs ht h hA hB ca cb pa na pb nb h₁ h₂

end CriticalAMO.Joint
