module

public import AA_Periodic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # From derivatives of actual transfer matrices to period variations

The product at step i+1 has the new transfer matrix on the left. The
derivative is taken entrywise, avoiding any choice of norm on matrices.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Periodic

open Matrix Filter
open scoped Topology
open ConePairing (Mat laurent)
open Tangent (c0 p0 q0 paramJet)

def leftProduct (M : ℕ → Mat) : ℕ → Mat
  | 0 => 1
  | i+1 => M i * leftProduct M i

def inverseProduct (N : ℕ → Mat) : ℕ → Mat
  | 0 => 1
  | i+1 => inverseProduct N i * N i

def firstVariation (M W : ℕ → Mat) : ℕ → Mat
  | 0 => 0
  | i+1 => W i * leftProduct M i + M i * firstVariation M W i

def EntryDerivative (F : ℝ → Mat) (D : Mat) (k : ℝ) : Prop :=
  ∀ a b : Fin 2, HasDerivAt (fun r => F r a b) (D a b) k

variable {k : ℝ} {F G : ℝ → Mat} {D E : Mat}

theorem EntryDerivative.mul (hf : EntryDerivative F D k) (hg : EntryDerivative G E k) :
    EntryDerivative (fun r => F r * G r) (D * G k + F k * E) k := by
  intro a b
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [add_add_add_comm]
  exact ((hf a 0).mul (hg 0 b)).add ((hf a 1).mul (hg 1 b))

theorem EntryDerivative.trace (hf : EntryDerivative F D k) :
    HasDerivAt (fun r => (F r).trace) D.trace k := by
  simp only [trace_fin_two]
  exact (hf 0 0).add (hf 1 1)

variable {q : ℕ} {M : ℝ → ℕ → Mat} {N W : ℕ → Mat}

theorem leftProduct_derivative
    (hd : ∀ i < q, ∀ a b : Fin 2, HasDerivAt (fun r => M r i a b) (W i a b) k) :
    EntryDerivative (fun r => leftProduct (M r) q) (firstVariation (M k) W q) k := by
  induction q with
  | zero =>
    intro a b
    exact hasDerivAt_const k ((1 : Mat) a b)
  | succ i ih =>
    have h : EntryDerivative (fun r => M r i) (W i) k := hd i (Nat.lt_succ_self _)
    exact h.mul (ih (fun j hj => hd j (Nat.lt_succ_of_lt hj)))

/-- The period derivative vanishes when the trace is locally zero.
Only the first q transfer matrices have to be differentiable. -/
theorem cycle_of_trace_zero (hinv : ∀ i < q, N i * M k i = 1)
    (hd : ∀ i < q, ∀ a b : Fin 2, HasDerivAt (fun r => M r i a b) (W i a b) k)
    (hz : ∀ᶠ r in 𝓝 k, (leftProduct (M r) q).trace = 0) :
    Cycle q (M k) N W (leftProduct (M k)) (inverseProduct N) (firstVariation (M k) W) := by
  refine ⟨hinv, rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  have hz' : HasDerivAt (fun r => (leftProduct (M r) q).trace) (0 : ℂ) k :=
    (hasDerivAt_const k (0 : ℂ)).congr_of_eventuallyEq hz
  exact (leftProduct_derivative hd).trace.unique hz'

theorem exists_cycle_of_trace_zero (hinv : ∀ i < q, N i * M k i = 1)
    (hd : ∀ i < q, ∀ a b : Fin 2, HasDerivAt (fun r => M r i a b) (W i a b) k)
    (hz : ∀ᶠ r in 𝓝 k, (leftProduct (M r) q).trace = 0) :
    ∃ D E V, Cycle q (M k) N W D E V ∧ (D q).trace = 0 :=
  ⟨_, _, _, cycle_of_trace_zero hinv hd hz, hz.self_of_nhds⟩

variable {α : Type*} {e s t : ℝ → ℂ} {de ds dt : ℂ}

/-- The phase is fixed in the parameter derivative. -/
theorem hasDerivAt_laurent (z : α → ℂ) (x : α)
    (he : HasDerivAt e de k) (hs : HasDerivAt s ds k) (ht : HasDerivAt t dt k)
    (a b : Fin 2) :
    HasDerivAt (fun r => laurent z (c0 (e r) (s r) (t r)) (p0 (t r)) (q0 (t r)) x a b)
      (ConeBridge.eval z (paramJet (s k) (t k) de ds dt) x a b) k := by
  fin_cases a <;> fin_cases b <;>
    simp [laurent, ConeBridge.eval, c0, p0, q0, paramJet]
  · rw [sub_sub]
    exact he.sub (hs.mul ht)
  · exact hs.add (ht.const_mul (z x)⁻¹)
  · exact hs.neg.sub (ht.const_mul (z x))
  · exact hs.mul ht

variable {z : α → ℂ} {x : ℕ → α} {G : α → Mat}

/-- An actual parameter curve of trace-zero centers provides all cycle data
with the explicit Laurent jet, including the derivative of the trace. -/
theorem exists_laurent_cycle (he : HasDerivAt e de k) (hs : HasDerivAt s ds k)
    (ht : HasDerivAt t dt k)
    (hinv : ∀ i < q, G (x i) *
      laurent z (c0 (e k) (s k) (t k)) (p0 (t k)) (q0 (t k)) (x i) = 1)
    (hz : ∀ᶠ r in 𝓝 k, (leftProduct
      (laurent z (c0 (e r) (s r) (t r)) (p0 (t r)) (q0 (t r)) ∘ x) q).trace = 0) :
    ∃ D E V, Cycle q (laurent z (c0 (e k) (s k) (t k)) (p0 (t k)) (q0 (t k)) ∘ x)
      (G ∘ x) (ConeBridge.eval z (paramJet (s k) (t k) de ds dt) ∘ x) D E V ∧
      (D q).trace = 0 :=
  exists_cycle_of_trace_zero (M := fun r =>
    laurent z (c0 (e r) (s r) (t r)) (p0 (t r)) (q0 (t r)) ∘ x)
      hinv (fun i _ => hasDerivAt_laurent z (x i) he hs ht) hz

end CriticalAMO.Periodic
