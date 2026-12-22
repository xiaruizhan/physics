module

public import AA_Periodic
public import AA_PositiveCycle
public import AA_Kernel

/-! # Periodic covariances and irrational kernel rigidity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Periodic
open Matrix ConePairing ConePositive PositiveCycle MeasureTheory
open Tangent (c0 p0 q0 horizontal vertical Jet)

variable {q : ℕ} {M N W D E V : ℕ → Mat} {k : ℝ}

theorem Cycle.preserves (c : Cycle q M N W D E V)
    (hp : ∀ i < q, Preserves k (M i)) (hd : ∀ i < q, (M i).det = 1)
    (i : ℕ) (hi : i ≤ q) : Preserves k (D i) ∧ (D i).det = 1 := by
  induction i with
  | zero => rw [c.start, det_one]; exact ⟨preserves_one k, rfl⟩
  | succ j ih =>
    obtain ⟨h,hh⟩ := ih (Nat.le_of_succ_le hi)
    rw [c.prod j hi, det_mul, hd j hi, hh, one_mul]
    exact ⟨(hp j hi).mul h, rfl⟩

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
  {x : ℕ → α} {T : α → α} {F G R : α → Mat}

/-- Given a trace-zero period and a vanishing first variation of that trace,
one obtains a nonzero positive weak covariance annihilating the variation. -/
theorem exists_law (hq : 0 < q)
    (hx : Set.InjOn x {i | i < q}) (hT : ∀ i < q, T (x i) = x (i+1))
    (hper : x q = x 0) (c : Cycle q (F ∘ x) (G ∘ x) (R ∘ x) D E V)
    (hp : ∀ i < q, Preserves k (F (x i))) (hd : ∀ i < q, (F (x i)).det = 1)
    (hc : (D q).trace = 0) :
    ∃ A : α → Mat, Density A ∧ Covariant T F G (law q x) A ∧
      (∀ᵐ a ∂law q x, Positive k (A a)) ∧ ¬ (A =ᵐ[law q x] 0) ∧
      (∫ a, (A a * (G a * R a)).trace ∂law q x) = 0 := by
  obtain ⟨hpD, hdD⟩ := c.preserves hp hd q le_rfl
  obtain ⟨a, -, hpos, hn⟩ := cycle_initial hpD hdD hc
  let A := a • D q
  refine ⟨atoms q x (transport D E A), density_atoms _ _ _,
    covariant hx hT hper c (a := a) rfl, ?_, ?_, annihilation hx c (a := a) rfl⟩
  · apply ae_law.mpr
    intro i hi
    rw [atoms_apply hx _ i hi]
    obtain ⟨h₁,h₂⟩ := c.preserves hp hd i hi.le
    exact positive_conj h₁ h₂ (c.left i hi.le) hpos
  · intro he
    have hzero := ae_law.mp he 0 hq
    rw [atoms_apply hx _ 0 hq] at hzero
    exact hn (by simpa only [transport, c.start, c.startInv, one_mul, mul_one,
      Pi.zero_apply] using hzero)

open scoped ComplexConjugate
open ConeBridge (eval Base L)

variable {e s t η : ℂ} {z : α → ℂ} {B : α → Mat}
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- Periodic version, for the actual critical family. The tangent is a
Laurent jet. Its period trace derivative is part of the cycle data. -/
theorem exists_laurent_law (hq : 0 < q)
    (hx : Set.InjOn x {i | i < q}) (hT : ∀ i < q, T (x i) = x (i+1))
    (hper : x q = x 0) (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t+(1-t^2)*(s^2-1) = 0) (he : starRingEnd ℂ e = e)
    (hz : ∀ a, ‖z a‖ = 1) (δ : Jet)
    (c : Cycle q (laurent z (c0 e s t) (p0 t) (q0 t) ∘ x) (G ∘ x)
      (ConeBridge.eval z δ ∘ x) D E V) (hc : (D q).trace = 0) :
    ∃ A : α → Mat, Density A ∧
      Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) G (law q x) A ∧
      (∀ᵐ a ∂law q x, Positive k (A a)) ∧ ¬ (A =ᵐ[law q x] 0) ∧
      (∫ a, (A a * (G a * ConeBridge.eval z δ a)).trace ∂law q x) = 0 := by
  refine exists_law hq hx hT hper c (fun i _ => preserves_laurent hs ht h he (hz _))
    (fun i _ => det_laurent h ?_) hc
  exact norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)

variable {A : α → Mat}

omit [MeasurableSingletonClass α] in
/-- Irrational version: any two nonzero positive covariance densities
annihilating velocities with the same vertical speed 1 give the same slope. -/
theorem positive_slope_unique [MeasurableEq α]
    (b : Base z T η (c0 e s t) (p0 t) (q0 t) G)
    (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t+(1-t^2)*(s^2-1) = 0)
    (hA : Density A) (hB : Density B)
    (ca : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) G μ A)
    (cb : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) G ν B)
    (pa : ∀ᵐ a ∂μ, Positive k (A a)) (na : ¬ (A =ᵐ[μ] 0))
    (pb : ∀ᵐ a ∂ν, Positive k (B a)) (nb : ¬ (B =ᵐ[ν] 0))
    {r₁ r₂ : ℂ}
    (hr : L μ b hA (r₁ • horizontal e s t + vertical e s t) = 0)
    (hr' : L ν b hB (r₂ • horizontal e s t + vertical e s t) = 0) :
    r₁ = r₂ := by
  have hs' := norm_ne_zero_iff.mp (show ‖s‖ ≠ 0 by rw [hs]; exact one_ne_zero)
  exact ConeBridge.slope_unique b hs' h hA hB ca cb
    (horizontal_ne_zero b hs ht h hA ca pa na)
    (horizontal_ne_zero b hs ht h hB cb pb nb) hr hr'

end CriticalAMO.Periodic
