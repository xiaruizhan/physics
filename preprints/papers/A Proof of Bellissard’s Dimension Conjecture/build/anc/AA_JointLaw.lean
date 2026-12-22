module

public import AA_WeakPair
public import AA_ConeLimit
public import Mathlib.Topology.Instances.Matrix

/-! # Closedness of the simultaneous covariance and velocity tests -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Joint
open MeasureTheory ConeLimit Matrix
open ConePairing (Mat)

variable {α β P : Type*} [TopologicalSpace α] [TopologicalSpace β]
  [MeasurableSpace α] [MeasurableSpace β] [TopologicalSpace P]

/-- The matrix measure is encoded by a scalar measure on phase × direction.
For the transport test, cycle M to the right of the trace. -/
structure Witness (ρ : ProbabilityMeasure (α × β)) (k : ℝ) (u v : β → ℝ)
    (T : α → α) (M N W : α → Mat) : Prop where
  pairing : (∫ p, (atom k u v p.2 * (N p.1 * W p.1)).trace ∂(ρ : Measure (α × β))) = 0
  transport : ∀ f : C(α, ℂ), ∀ C : Mat,
    (∫ p, f (T p.1) * (atom k u v p.2 * (N p.1 * C * M p.1)).trace ∂(ρ : Measure (α × β))) =
    ∫ p, f p.1 * (atom k u v p.2 * C).trace ∂(ρ : Measure (α × β))

def Attained (k : ℝ) (u v : β → ℝ) (T : α → α) (M N W : α → Mat) : Prop :=
  ∃ ρ, Witness ρ k u v T M N W

variable {u v : β → ℝ}

omit [MeasurableSpace α] [MeasurableSpace β] in
private theorem continuous_atom {k : P → ℝ} {y : P → β} (hk : Continuous k)
    (hu : Continuous u) (hv : Continuous v) (hy : Continuous y) :
    Continuous (fun p => atom (k p) u v (y p)) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [atom, ConePositive.rankJ, ConePositive.fx, ConePositive.r] <;> fun_prop

variable [CompactSpace α] [CompactSpace β] [T2Space α] [T2Space β]
  [BorelSpace α] [BorelSpace β] [SecondCountableTopology β]

/-- Weak compactness as a closed projection: this also handles sequences
of moving parameters and velocities, without selecting a measurable family. -/
theorem closed_attained {k : P → ℝ} {T : P → α → α} {M N W : P → α → Mat}
    (hk : Continuous k) (hu : Continuous u) (hv : Continuous v)
    (hT : Continuous (fun p : P × α => T p.1 p.2))
    (hM : Continuous (fun p : P × α => M p.1 p.2))
    (hN : Continuous (fun p : P × α => N p.1 p.2))
    (hW : Continuous (fun p : P × α => W p.1 p.2)) :
    IsClosed {p | Attained (k p) u v (T p) (M p) (N p) (W p)} := by
  let L : Option (C(α, ℂ) × Mat) → P × (α × β) → ℂ
    | none, (p,x,y) => (atom (k p) u v y * (N p x * W p x)).trace
    | some (f,C), (p,x,y) => f (T p x) * (atom (k p) u v y * (N p x * C * M p x)).trace
  let R : Option (C(α, ℂ) × Mat) → P × (α × β) → ℂ
    | none, _ => 0
    | some (f,C), (p,x,y) => f x * (atom (k p) u v y * C).trace
  have hadd : Continuous (fun w : P × (α × β) => (w.1,w.2.1)) := by fun_prop
  have ha : Continuous (fun w : P × (α × β) => atom (k w.1) u v w.2.2) :=
    continuous_atom (hk.comp continuous_fst) hu hv continuous_snd.snd
  have hl : ∀ i, Continuous (L i) := by
    rintro (_ | ⟨f,C⟩)
    · exact (ha.matrix_mul ((hN.comp hadd).matrix_mul (hW.comp hadd))).matrix_trace
    · exact (f.continuous.comp (hT.comp hadd)).mul
        (ha.matrix_mul (((hN.comp hadd).matrix_mul (continuous_const (y := C))).matrix_mul
          (hM.comp hadd))).matrix_trace
  have hr : ∀ i, Continuous (R i) := by
    rintro (_ | ⟨f,C⟩)
    · exact continuous_const
    · exact (f.continuous.comp continuous_snd.fst).mul
        (ha.matrix_mul (continuous_const (y := C))).matrix_trace
  convert WeakPair.closed_moments hl hr using 1
  ext p
  simp only [Set.mem_ofPred_eq]
  unfold Attained
  apply exists_congr
  intro μ
  constructor
  · rintro hw (_ | ⟨f,C⟩)
    · simpa [L,R] using hw.pairing
    · exact hw.transport f C
  · intro h
    exact ⟨by simpa [L,R] using h none, fun f C => h (some (f,C))⟩

end CriticalAMO.Joint
