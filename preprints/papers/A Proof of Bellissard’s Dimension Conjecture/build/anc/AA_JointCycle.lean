module

public import AA_JointLaw
public import AA_CycleLaw
public import AA_ConeLift

/-! # Periodic centers give attained joint probability tests

All phase tests are localized to the finite orbit and its image before applying
weak covariance. No uniform bounds on periods or densities enter this direction.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Joint

open MeasureTheory Matrix
open ConePairing (Mat Test Covariant laurent)
open ConeLift (u v Dir)
open Tangent (c0 p0 q0 Jet)
open Periodic (Cycle law)

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {q : ℕ} {x : ℕ → α} {T : α → α} {F G R A : α → Mat} {k : ℝ}

private theorem finite_test (s : Finset α) (f : α → ℂ) :
    ∃ g : α → ℂ, Test g ∧ ∀ a ∈ s, g a = f a := by
  classical
  let g (s : Finset α) (x : α) :=
    ∑ a ∈ s, ({a} : Set α).indicator (fun _ => f a) x
  have hg (s : Finset α) : Test (g s) := by
    induction s using Finset.induction_on with
    | empty => simpa [g] using (Test.const (X := α) 0)
    | @insert a s ha ih =>
      have hi : Test (({a} : Set α).indicator (fun _ => f a)) :=
        ⟨measurable_const.indicator (measurableSet_singleton _), ‖f a‖,
          fun x => norm_indicator_le_norm_self (fun _ => f a) x⟩
      simpa only [g, Finset.sum_insert ha] using hi.add ih
  refine ⟨g s, hg s, fun a ha => ?_⟩
  simp [g, Set.indicator, ha]

private theorem transport (ca : Covariant T F G (law q x) A) (f : α → ℂ) (C : Mat) :
    (∫ a, f (T a) * (A a * (G a * C * F a)).trace ∂law q x) =
      ∫ a, f a * (A a * C).trace ∂law q x := by
  classical
  obtain ⟨g,hg,he⟩ := finite_test
    (((Finset.range q).image x) ∪ ((Finset.range q).image (T ∘ x))) f
  refine Eq.trans (integral_congr_ae (Periodic.ae_law.mpr ?_))
    ((ca g hg C).trans (integral_congr_ae (Periodic.ae_law.mpr ?_)))
  · intro i hi
    have h : T (x i) ∈ (Finset.range q).image (T ∘ x) :=
      Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    dsimp only
    rw [he _ (Finset.mem_union_right _ h), ConePairing.conj,
      ← mul_assoc (A (x i)), trace_mul_comm _ (F (x i))]
    simp only [mul_assoc]
  · intro i hi
    have h : x i ∈ (Finset.range q).image x := Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
    dsimp only
    rw [he _ (Finset.mem_union_left _ h)]

variable [TopologicalSpace α] {D E V : ℕ → Mat}

/-- Convert a nonzero positive periodic density to a normalized joint witness. -/
theorem attained_of_law (ca : Covariant T F G (law q x) A)
    (hp : ∀ᵐ a ∂law q x, ConePositive.Positive k (A a)) (hn : ¬ A =ᵐ[law q x] 0)
    (hz : (∫ a, (A a * (G a * R a)).trace ∂law q x) = 0) :
    Attained k u v T F G R := by
  obtain ⟨ρ,c,_,h⟩ := ConeLift.exists_lift hp hn
  have hw (f : α → ℂ) (B : α → Mat) :
      (∫ p, f p.1 * (ConeLimit.atom k u v p.2 * B p.1).trace ∂(ρ : Measure (α × Dir))) =
        (c : ℂ) * ∫ a, f a * (A a * B a).trace ∂law q x := by
    simpa only [Matrix.mul_smul, trace_smul, smul_eq_mul] using h (fun a => f a • B a)
  refine ⟨ρ, ?_, ?_⟩
  · rw [h (fun a => G a * R a), hz, mul_zero]
  · intro f C
    rw [hw (fun a => f (T a)) (fun a => G a * C * F a), hw f (fun _ => C), transport ca f C]

theorem attained_of_cycle (hq : 0 < q)
    (hx : Set.InjOn x {i | i < q}) (hT : ∀ i < q, T (x i) = x (i+1))
    (hper : x q = x 0) (c : Cycle q (F ∘ x) (G ∘ x) (R ∘ x) D E V)
    (hp : ∀ i < q, PositiveCycle.Preserves k (F (x i))) (hd : ∀ i < q, (F (x i)).det = 1)
    (hc : (D q).trace = 0) : Attained k u v T F G R := by
  obtain ⟨_, _, ca, pa, na, hz⟩ := Periodic.exists_law hq hx hT hper c hp hd hc
  exact attained_of_law ca pa na hz

variable {e s t : ℂ} {z : α → ℂ}

/-- The exact Laurent-cycle hypotheses of `Periodic.exists_laurent_law`,
with only a topology added for the continuous tests in `Attained`. -/
theorem attained_of_laurent_cycle (hq : 0 < q)
    (hx : Set.InjOn x {i | i < q}) (hT : ∀ i < q, T (x i) = x (i+1))
    (hper : x q = x 0) (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t+(1-t^2)*(s^2-1) = 0) (he : starRingEnd ℂ e = e)
    (hz : ∀ a, ‖z a‖ = 1) (δ : Jet)
    (c : Cycle q (laurent z (c0 e s t) (p0 t) (q0 t) ∘ x) (G ∘ x)
      (ConeBridge.eval z δ ∘ x) D E V) (hc : (D q).trace = 0) :
    Attained k u v T (laurent z (c0 e s t) (p0 t) (q0 t)) G (ConeBridge.eval z δ) := by
  obtain ⟨_, _, ca, pa, na, hv⟩ :=
    Periodic.exists_laurent_law hq hx hT hper hs ht h he hz δ c hc
  exact attained_of_law ca pa na hv

end CriticalAMO.Joint
