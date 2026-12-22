module

public import AA_EndJet
public import AA_Tangent
import Mathlib.Tactic.Abel

/-! # A three-moment obstruction to constant conjugacy (K6) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Deformation
open Matrix Tangent

/-- U = A₀/2, X = A₁, Y = A₋₁. The constant coefficient from
the nonnegative side. -/
def middle (C Q U X : Mat) (η : ℂ) : Mat :=
  Tangent.comm U C + (Q * X - η • (X * Q))

def jet (C P Q U X : Mat) (η : ℂ) : Jet :=
  (middle C Q U X η, Tangent.comm P U, Tangent.comm U Q)

/-- The constant Fourier coefficient of A(ηz)M(z)=M(z)A(z). -/
def Balanced (C P Q U X Y : Mat) (η : ℂ) : Prop :=
  middle C Q U X η = -middle C P U Y η⁻¹

/-- Pairing against a variation with both Laurent ends fixed. -/
def horizontal (U X Y V W R : Mat) : ℂ :=
  2 * (U * V).trace + (X * W).trace + (Y * R).trace

variable {C P Q U X Y V W R : Mat} {η : ℂ}

private theorem half_gauge {H : Mat}
    (h₀ : Tangent.comm H C = middle C Q U X η) (h₁ : Tangent.comm H Q = Tangent.comm U Q) :
    Q * (U-H) = (U-H) * Q ∧
    Q * X - η • (X * Q) = C * (U-H) - (U-H) * C := by
  unfold middle at h₀
  unfold Tangent.comm at h₀ h₁
  constructor
  · rw [mul_sub, sub_mul]
    rw [sub_eq_sub_iff_add_eq_add] at h₁ ⊢
    rw [add_comm, h₁, add_comm]
  · rw [mul_sub, sub_mul, ← sub_eq_iff_eq_add'.mpr h₀]
    abel

/-- Nonzero horizontal pairing rules out a constant gauge. No assumptions
on irrationality, convergence of Fourier series or analytic frames. -/
theorem not_gauge (ht : Q.trace = 1) (hi : Q*Q = Q)
    (ht' : P.trace = 1) (hi' : P*P = P)
    (hb : Balanced C P Q U X Y η)
    (hv : V.trace = 0) (hw : W.trace = 0) (hr : R.trace = 0)
    (hq : Q * W = 0) (he : Q * V = C * W)
    (hp : P * R = 0) (hd : P * V = C * R)
    (hn : horizontal U X Y V W R ≠ 0) :
    jet C P Q U X η ∉ G C P Q := by
  rintro ⟨H,hH⟩
  rw [gauge_apply, jet, Prod.mk.injEq, Prod.mk.injEq] at hH
  obtain ⟨h₀,h₁,h₂⟩ := hH
  obtain ⟨hq₁,hq₂⟩ := half_gauge h₀ h₂
  have h₀' : Tangent.comm (-H) C = middle C P U Y η⁻¹ := by
    rw [show Tangent.comm (-H) C = -Tangent.comm H C by simp [Tangent.comm, sub_eq_add_neg, add_comm],
      h₀, show middle C Q U X η = _ from hb, neg_neg]
  have h₁' : Tangent.comm (-H) P = Tangent.comm U P := by
    rw [show Tangent.comm (-H) P = -Tangent.comm H P by simp [Tangent.comm, sub_eq_add_neg, add_comm],
      h₁, Tangent.comm, Tangent.comm, neg_sub]
  obtain ⟨hp₁,hp₂⟩ := half_gauge h₀' h₁'
  have hx := EndJet.end_trace ht hi hq₁ hq₂ hv hw hq he
  have hy := EndJet.end_trace ht' hi' hp₁ hp₂ hv hr hp hd
  simp only [sub_mul, neg_mul, trace_sub, trace_neg] at hx hy
  apply hn
  unfold horizontal
  linear_combination hx + hy

end CriticalAMO.Deformation
