module

public import AA_GalerkinStrip
public import AA_GalerkinSystem

/-! # Testing on a basis of real-line restrictions

The choice of extensions outside the strip is irrelevant. No
positive-definiteness is postulated on a space of global functions.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open MeasureTheory Matrix Set
open scoped ComplexConjugate

variable {ι : Type*} [Fintype ι] {h c : ℝ} {L : Operator}
  {u : Trial} {f g d : Data} {e : ι → Trial}

theorem test_sub (hf : MemLp f 2) (hg : MemLp g 2) (hd : MemLp d 2) :
    test f (g-d) = test f g - test f d := by
  simp only [test,Pi.sub_apply,mul_sub]
  exact integral_sub (test_integrable hf hg) (test_integrable hf hd)

theorem test_sum {v : ι → Data} (hf : MemLp f 2) (hv : ∀ i, MemLp (v i) 2) (t : ι → ℂ) :
    test f (∑ i, t i • v i) = ∑ i, t i * test f (v i) := by
  simp only [test,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp_rw [mul_left_comm (conj (f _)) (t _) (v _ _)]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  exact fun i _ => (test_integrable hf (hv i)).const_mul _

theorem test_span {v : ι → Data} (hv : ∀ i, MemLp (v i) 2) (hg : MemLp g 2)
    (hs : f ∈ Submodule.span ℂ (range v)) (he : ∀ i, test (v i) g = 0) :
    test f g = 0 := by
  obtain ⟨t,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs
  simp only [test,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,Finset.sum_mul,
    mul_assoc]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
    simpa only [test] using (show ∑ i, conj (t i) * test (v i) g = 0 by simp [he])
  exact fun i _ => (test_integrable (hv i) hg).const_mul _

def combine (e : ι → Trial) (t : ι → ℂ) : Trial := ∑ i, t i • e i

def tested (L : Operator) (e : ι → Trial) : Matrix ι ι ℂ :=
  Matrix.of fun i j => test (line (e i)) (L (e j))

def trials (e : ι → Trial) : Submodule ℂ Data :=
  Submodule.span ℂ (range (fun i => line (e i)))

theorem combine_mem (he : ∀ i, e i ∈ space h) (t : ι → ℂ) : combine e t ∈ space h :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i)

theorem combine_line (e : ι → Trial) (t : ι → ℂ) : line (combine e t) ∈ trials e := by
  unfold combine trials
  rw [map_sum]
  simp_rw [map_smul]
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨t,rfl⟩

theorem Coercive.mulVec (a : Coercive h c L)
    (he : ∀ i, e i ∈ space h) (t : ι → ℂ) (i : ι) :
    (tested L e *ᵥ t) i = test (line (e i)) (L (combine e t)) := by
  unfold combine
  rw [map_sum]
  simp_rw [map_smul]
  rw [test_sum (line_lp a.step (he i)) (fun j => a.lp _ (he j))]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem Coercive.injective (a : Coercive h c L)
    (he : ∀ i, e i ∈ space h) (hi : LinearIndependent ℂ (fun i => line (e i)))
    (t : ι → ℂ) (ht : tested L e *ᵥ t = 0) : t = 0 := by
  have hm := combine_mem he t
  have hz := a.line_zero hm (test_span (fun i => line_lp a.step (he i)) (a.lp _ hm)
    (combine_line e t) (fun i => by rw [← a.mulVec he,ht]; rfl))
  unfold combine at hz
  simp only [map_sum,map_smul] at hz
  exact funext (Fintype.linearIndependent_iff.mp hi t hz)

/-- The residual vanishes against every trial trace, including those of
the actual solutions used to generate the system. -/
theorem Coercive.orthogonal (a : Coercive h c L)
    (he : ∀ i, e i ∈ space h) (hg : MemLp g 2) {t : ι → ℂ}
    (ht : tested L e *ᵥ t = fun i => test (line (e i)) g)
    (hf : f ∈ trials e) : test f (L (combine e t) - g) = 0 := by
  have hm := a.lp _ (combine_mem he t)
  refine test_span (fun i => line_lp a.step (he i)) (hm.sub hg) hf ?_
  intro i
  rw [test_sub (line_lp a.step (he i)) hm hg,← a.mulVec he,ht,sub_self]

theorem Coercive.interpolation (a : Coercive h c L)
    (he : ∀ i, e i ∈ space h) (hg : MemLp g 2) {t : ι → ℂ}
    (ht : tested L e *ᵥ t = fun i => test (line (e i)) g)
    (hu : u ∈ space h) (hs : line u ∈ trials e) (hsu : L u = g)
    {w : ℂ} (hw : |w.im| ≤ h/4) :
    combine e t w = u w := by
  have hz := a.orthogonal he hg ht ((trials e).sub_mem (combine_line e t) hs)
  rw [← map_sub,← hsu,← map_sub] at hz
  have eq := a.zero ((space h).sub_mem (combine_mem he t) hu) hz hw
  exact sub_eq_zero.mp eq

theorem Coercive.control (a : Coercive h c L)
    (he : ∀ i, e i ∈ space h) (hg : MemLp g 2) {t : ι → ℂ}
    (ht : tested L e *ᵥ t = fun i => test (line (e i)) g)
    {w : ℂ} (hw : |w.im| ≤ h/4) :
    h * (c * ‖combine e t w‖)^2 ≤ mass g := by
  have hm := combine_mem he t
  have hz := a.orthogonal he hg ht (combine_line e t)
  rw [test_sub (line_lp a.step hm) (a.lp _ hm) hg] at hz
  exact a.estimate hm hg (sub_eq_zero.mp hz) hw

/-- Choose actual trial functions above a basis of traces. This works
also when all of the data vanish, giving an empty family. -/
theorem choose_trials {J : Type*} {v : J → Trial} (hv : ∀ j, v j ∈ space h)
    (s : Finset J) :
    ∃ (b : Set Data) (_ : b.Finite) (e : b → Trial),
      (∀ i, e i ∈ space h) ∧ LinearIndependent ℂ (fun i => line (e i)) ∧
      ∀ j ∈ s, line (v j) ∈ trials e := by
  let f : J → Data := fun j => line (v j)
  obtain ⟨b,hb,hs,hi⟩ := exists_linearIndependent ℂ (f '' (s : Set J))
  have h (i : b) : ∃ j, line (v j) = (i : Data) := by
    obtain ⟨j,_,hj⟩ := hb i.property
    exact ⟨j,hj⟩
  choose a ha using h
  refine ⟨b,((Finset.finite_toSet s).image f).subset hb,fun i => v (a i),fun _ => hv _,?_,?_⟩
  · simpa only [ha] using hi
  intro j hj
  unfold trials
  simp only [ha,Subtype.range_coe,hs]
  exact Submodule.subset_span ⟨j,hj,rfl⟩

end CriticalAMO.Galerkin
