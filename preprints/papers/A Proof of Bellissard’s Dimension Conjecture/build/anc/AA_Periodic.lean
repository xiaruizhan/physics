module

public import AA_ConeBridge


/-! # A trace-zero period supplies a covariant functional (K8) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Periodic
open Matrix ConePairing

/-- The period products, their left inverses, and their first variations.
We keep a sequence rather than selecting eigenvectors. -/
structure Cycle (q : ℕ) (M N W D E V : ℕ → Mat) : Prop where
  inv : ∀ i < q, N i * M i = 1
  start : D 0 = 1
  startInv : E 0 = 1
  startDeriv : V 0 = 0
  prod : ∀ i < q, D (i+1) = M i * D i
  invProd : ∀ i < q, E (i+1) = E i * N i
  variation : ∀ i < q, V (i+1) = W i * D i + M i * V i
  traceDeriv : (V q).trace = 0

def transport (D E : ℕ → Mat) (A : Mat) (i : ℕ) := D i * A * E i

variable {q : ℕ} {M N W D E V : ℕ → Mat}

theorem Cycle.left (c : Cycle q M N W D E V) (j : ℕ) (hj : j ≤ q) :
    E j * D j = 1 := by
  induction j with
  | zero => rw [c.start, c.startInv, one_mul]
  | succ j ih =>
    rw [c.invProd j hj, c.prod j hj, Matrix.mul_assoc, ← Matrix.mul_assoc (N j),
      c.inv j hj, one_mul]
    exact ih (Nat.le_of_succ_le hj)

theorem Cycle.step (c : Cycle q M N W D E V) (A : Mat) (i : ℕ) (hi : i < q) :
    transport D E A (i+1) = M i * transport D E A i * N i := by
  simp only [transport, c.prod i hi, c.invProd i hi, Matrix.mul_assoc]

theorem Cycle.closes (c : Cycle q M N W D E V) {A : Mat} {a : ℂ} (h : A = a • D q) :
    transport D E A q = transport D E A 0 := by
  have hr : D q * E q = 1 := mul_eq_one_comm.mp (c.left q le_rfl)
  simp only [transport, h, c.start, c.startInv, one_mul, mul_one,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_assoc, hr]

theorem Cycle.difference (c : Cycle q M N W D E V) (A : Mat) (i : ℕ) (hi : i < q) :
    (transport D E A i * (N i * W i)).trace =
      (A * E (i+1) * V (i+1)).trace - (A * E i * V i).trace := by
  rw [c.invProd i hi, c.variation i hi, mul_add, trace_add]
  have he : A * (E i * N i) * (M i * V i) = A * E i * V i := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (N i), c.inv i hi,
      one_mul, Matrix.mul_assoc]
  rw [he, add_sub_cancel_right, ← Matrix.mul_assoc (A * (E i * N i)), trace_mul_cycle]
  simp only [transport, Matrix.mul_assoc]

/-- The functional on the tangent to the center trace is zero. -/
theorem Cycle.sum_zero (c : Cycle q M N W D E V) {A : Mat} {a : ℂ} (h : A = a • D q) :
    ∑ i ∈ Finset.range q, (transport D E A i * (N i * W i)).trace = 0 := by
  have hr : D q * E q = 1 := mul_eq_one_comm.mp (c.left q le_rfl)
  rw [Finset.sum_congr rfl (fun i hi => c.difference A i (Finset.mem_range.mp hi)),
    Finset.sum_range_sub (fun j => (A * E j * V j).trace)]
  simp [h, c.startDeriv, hr, c.traceDeriv]

section atomic
open MeasureTheory
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {x : ℕ → α} {T : α → α}

/-- Counting measure on one orbit, without normalization. -/
def law (q : ℕ) (x : ℕ → α) : Measure α :=
  ∑ i ∈ Finset.range q, Measure.dirac (x i)

instance finite_law : IsFiniteMeasure (law q x) := by
  unfold law
  infer_instance

theorem integrate (f : α → ℂ) :
    ∫ t, f t ∂law q x = ∑ i ∈ Finset.range q, f (x i) := by
  unfold law
  rw [integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp only [integral_dirac]

theorem ae_law {p : α → Prop} :
    (∀ᵐ a ∂law q x, p a) ↔ ∀ i < q, p (x i) := by
  simp [law, ae_finsetSum_measure_iff, ae_dirac_eq]

open scoped Classical in
def atoms (q : ℕ) (x : ℕ → α) (B : ℕ → Mat) (t : α) : Mat :=
  ∑ i ∈ Finset.range q, if t = x i then B i else 0

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
theorem atoms_apply (hx : Set.InjOn x {i | i < q}) (B : ℕ → Mat) (i : ℕ) (hi : i < q) :
    atoms q x B (x i) = B i := by
  unfold atoms
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
  · simp
  intro j hj hji
  exact ite_eq_right fun e => hji (hx (Finset.mem_range.mp hj) hi e.symm)

theorem density_atoms (q : ℕ) (x : ℕ → α) (B : ℕ → Mat) : Density (atoms q x B) := by
  classical
  intro i j
  have h (n : ℕ) : Test (fun t => (if t = x n then B n else (0 : Mat)) i j) := by
    have he (t : α) : (if t = x n then B n else (0 : Mat)) i j =
        (if t = x n then B n i j else 0) := by split <;> rfl
    simp only [he]
    refine ⟨Measurable.ite (measurableSet_singleton (x n)) measurable_const measurable_const,
      ‖B n i j‖, fun t => ?_⟩
    by_cases ht : t = x n <;> simp [ht]
  have aux (S : Finset ℕ) :
      Test (fun t => ∑ n ∈ S, (if t = x n then B n else (0 : Mat)) i j) := by
    induction S using Finset.induction_on with
    | empty => simpa using (Test.const (X := α) 0)
    | @insert n S hn ih => simpa only [Finset.sum_insert hn] using (h n).add ih
  simpa only [atoms, Matrix.sum_apply] using aux (Finset.range q)

private theorem shift_sum {f : ℕ → ℂ} (hf : f q = f 0) :
    ∑ i ∈ Finset.range q, f (i+1) = ∑ i ∈ Finset.range q, f i := by
  have h := Finset.sum_range_succ' f q
  rw [Finset.sum_range_succ, hf] at h
  exact (add_right_cancel h).symm

/-- On a finite orbit the transport closes and the weak identity is exact. -/
theorem covariant {F G : α → Mat} {A : Mat} {a : ℂ}
    (hx : Set.InjOn x {i | i < q}) (hT : ∀ i < q, T (x i) = x (i+1))
    (hper : x q = x 0) (c : Cycle q (F ∘ x) (G ∘ x) W D E V)
    (ha : A = a • D q) :
    Covariant T F G (law q x) (atoms q x (transport D E A)) := by
  intro f _ C
  let g : ℕ → ℂ := fun i => f (x i) * (transport D E A i * C).trace
  have hg : g q = g 0 := by simp only [g, hper, c.closes ha]
  rw [integrate, integrate]
  refine Eq.trans ?_ ((shift_sum hg).trans ?_)
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [hT i hi', ConePairing.conj, atoms_apply hx _ i hi']
    simp only [g, c.step A i hi', Function.comp_apply]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [atoms_apply hx _ i (Finset.mem_range.mp hi)]

theorem annihilation {F G R : α → Mat} {A : Mat} {a : ℂ}
    (hx : Set.InjOn x {i | i < q}) (c : Cycle q (F ∘ x) (G ∘ x) (R ∘ x) D E V)
    (ha : A = a • D q) :
    (∫ t, (atoms q x (transport D E A) t * (G t * R t)).trace ∂law q x) = 0 := by
  rw [integrate]
  apply Eq.trans _ (c.sum_zero ha)
  apply Finset.sum_congr rfl
  intro i hi
  rw [atoms_apply hx _ i (Finset.mem_range.mp hi)]
  rfl

end atomic
end CriticalAMO.Periodic
