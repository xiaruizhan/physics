module

public import AA_WronskianVisits
public import AA_CenterResponse

/-! # Normalized real cycles for the two-energy pairing -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge
open Tangent (Jet Mat)

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k : ℝ} {s : ℂ}

structure Cycle (S : Equiv.Perm ι) (h e : ℝ) (s : ℂ) (k : ℝ) where
  a : ι → Circle
  x : ι → ℂ
  y : ι → ℂ
  phase : ∀ i, a (S i) = rot h (a i)
  plane : ∀ i, RealPlane k (x i) (y i)
  step : ∀ i, ∃ ε : ℂ, ε^2 = 1 ∧
    F e s k (a i) 0 0 * x i + F e s k (a i) 0 1 * y i = ε * x (S i) ∧
    F e s k (a i) 1 0 * x i + F e s k (a i) 1 1 * y i = ε * y (S i)
  mass : ∑ i, (‖x i‖^2 + ‖y i‖^2) = 1

namespace Cycle
variable (c : Cycle S h e s k)

def A (i : ι) : Mat := rankJ (c.x i) (c.y i)
def L (J : Jet) : ℂ :=
  ∑ i, (c.A i * (N e s k (c.a i) * eval z J (c.a i))).trace

def Responds (J : Jet) : Prop :=
  c.L J = 0 ∧ c.L (Response.H e s k) = ConePositive.r k

def AtPhase (q : ℕ) (ζ : ℂ) : Prop := ∀ i, (c.a i : ℂ)^q = ζ

def point (i : ι) := (c.a i : ℂ)

theorem orbit : Orbit S h c.point :=
  ⟨fun _ => Circle.norm_coe _, fun i => by rw [point,c.phase]; rfl⟩

end Cycle
end CriticalAMO.Wronskian
