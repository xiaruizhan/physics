module

public import AA_WronskianDouble
public import AA_CenterSlope

/-! # Construct the normalized cycles for (Q9) at both central phases

The two curves may have different energies, slope and phase sign, but
both cycles live on exactly the same index type and permutation.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle Chambers Filter
open Tangent (Jet Mat)
open Complex (I)
open scoped Topology

variable {q : ℕ} {h e k : ℝ} {s : ℂ} {p : ℕ → Circle} {D E V : ℕ → Mat} {J : Jet}

private theorem preserves_product
    (c : Periodic.Cycle q (F e s k ∘ p) (N e s k ∘ p) (eval z J ∘ p) D E V)
    (hs : ‖s‖ = 1) (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (i : ℕ) (hi : i ≤ q) :
    (D i).det = 1 ∧ Preserves k (D i) := by
  induction i with
  | zero => rw [c.start]; exact ⟨Matrix.det_one,preserves_one _⟩
  | succ i ih =>
    obtain ⟨hd,hp⟩ := ih (Nat.le_of_succ_le hi)
    rw [c.prod _ hi]
    refine ⟨?_,Preserves.mul ?_ hp⟩
    · rw [Matrix.det_mul,hd,mul_one]
      exact det_laurent (z := z) (a := p i) hS (Circle.coe_ne_zero _)
    · exact preserves_laurent (z := z) (a := p i) hs rfl hS (by simp) (Circle.norm_coe _)

/-- A differentiable trace-zero period, at any common q-th power
of the phases, yields a normalized signed double cycle. -/
theorem exists_response (hq : 0 < q)
    (c : Periodic.Cycle q (F e s k ∘ p) (N e s k ∘ p) (eval z J ∘ p) D E V)
    (hs : ‖s‖ = 1) (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (ht : (D q).trace = 0)
    (hp : ∀ i < q, rot h (p i) = p (i+1)) (hw : p q = p 0)
    {ζ : ℂ} (hz : ∀ i, (p i : ℂ)^q = ζ) :
    ∃ b : Cycle (twice q) h e s k, b.Responds J ∧ b.AtPhase q ζ := by
  have hd := preserves_product c hs hS
  have hD := neg_square (hd q le_rfl).1 ht
  let v : Pair := (ConePositive.r k + 1,I*k)
  have hv : RealPlane k v.1 v.2 := by simpa [v,fx] using frame_real k 1 0
  have hn : v.1 ≠ 0 := by
    simpa [v] using Complex.ofReal_ne_zero.mpr (add_pos (r_pos k) zero_lt_one).ne'
  let w := orbitPair q D v
  let a (i : Fin q × Bool) := p i.1.val
  have hphase (i : Fin q × Bool) : a (twice q i) = rot h (a i) := by
    obtain ⟨i,b⟩ := i
    change a (twice q (i,b)) = rot h (p i.val)
    rw [hp _ i.isLt]
    rcases lt_or_eq_of_le (show i.val+1 ≤ q from i.isLt) with hi|hi
    · rw [twice_inner _ hi]
    · rw [twice_last _ hi,hi,hw]
  have hplane (i : Fin q × Bool) : RealPlane k (w i).1 (w i).2 := by
    have hstart : RealPlane k (start (D q) v i.2).1 (start (D q) v i.2).2 := by
      unfold start
      split
      · exact (hd q le_rfl).2 _ _ hv
      · exact hv
    exact (hd i.1.val i.1.isLt.le).2 _ _ hstart
  have hstep (i : Fin q × Bool) : ∃ ε : ℂ, ε^2 = 1 ∧
      F e s k (a i) 0 0 * (w i).1 + F e s k (a i) 0 1 * (w i).2 = ε * (w (twice q i)).1 ∧
      F e s k (a i) 1 0 * (w i).1 + F e s k (a i) 1 1 * (w i).2 = ε * (w (twice q i)).2 := by
    rcases orbitPair_step c hD v i with he | he
    · exact ⟨1,by norm_num,by rw [one_mul]; exact congrArg Prod.fst he,
        by rw [one_mul]; exact congrArg Prod.snd he⟩
    · exact ⟨-1,by norm_num,by rw [neg_one_mul]; exact congrArg Prod.fst he,
        by rw [neg_one_mul]; exact congrArg Prod.snd he⟩
  have hne : ∃ i, (w i).1 ≠ 0 := by
    exact ⟨(⟨0,hq⟩,false), by simpa [w,orbitPair,c.start,start,mv_one] using hn⟩
  let b : Raw (twice q) h e s k :=
    ⟨a,fun i => (w i).1,fun i => (w i).2,hphase,hplane,hstep,hne⟩
  exact ⟨b.normalized,b.response (orbitPair_sum c (fun j hj => (hd j hj).1) ht v) hs hS,
    fun i => hz i.1.val⟩

private theorem center_phase_choice {ζ : ℂ} (hq : 0 < q) (hζ : ζ = I ∨ ζ = -I) :
    ∃ x : Circle, (x:ℂ)^q = ζ ∧ ζ + ζ⁻¹ = 0 := by
  rcases hζ with rfl | rfl
  · exact ⟨centerPhase q,centerPhase_pow hq,by rw [Complex.inv_I,add_neg_cancel]⟩
  · exact ⟨(centerPhase q)⁻¹,by rw [Circle.coe_inv,inv_pow,centerPhase_pow hq,Complex.inv_I],
      by rw [inv_neg,Complex.inv_I,neg_neg,neg_add_cancel]⟩

private theorem phases_pow (hη : IsPrimitiveRoot (root h) q) (x : Circle) (j : ℕ) :
    (phases h x j : ℂ)^q = (x:ℂ)^q := by
  rw [phases,Circle.coe_mul,Circle.coe_pow,mul_pow,pow_right_comm]
  rw [show (Circle.exp (2 * Real.pi * h):ℂ)^q = 1 from hη.pow_eq_one,one_pow,one_mul]

/-- (Q9) for either central phase, from the actual center equation
along a differentiable graph in the energy chart. -/
theorem exists_initial {g : ℝ → ℝ} {d : ℝ} (hq : 0 < q) (hη : IsPrimitiveRoot (root h) q)
    (hd : HasDerivAt g d k) (hr : (Energy.chart 1).Regular (g k) k)
    (hz : ∀ᶠ t in 𝓝 k, center (root h) q (g t) (Energy.phase 1 (g t) t) (I*t) = 0)
    (ζ : ℂ) (hζ : ζ = I ∨ ζ = -I) :
    ∃ c : Cycle (twice q) h (g k) (Energy.phase 1 (g k) k) k,
      c.Responds ((Energy.chart 1).velocity (g k) k d) ∧ c.AtPhase q ζ := by
  obtain ⟨x,hx,hc⟩ := center_phase_choice hq hζ
  obtain ⟨_,hp,hw⟩ := phases_cycle hη x
  obtain ⟨he,hδ⟩ := hr.2 g d rfl hd
  have ht : HasDerivAt (fun t : ℝ => I*t) I k := by
    simpa using ((hasDerivAt_id' k).ofReal_comp.const_mul I)
  have hinv (j : ℕ) (_ : j < q) :
      N (g k) (Energy.phase 1 (g k) k) k (phases h x j) *
      F (g k) (Energy.phase 1 (g k) k) k (phases h x j) = 1 :=
    (inverse_products (z := z) (x := phases h x j) hr.1.2 (Circle.coe_ne_zero _)).1
  have hzero : ∀ᶠ t in 𝓝 k,
      (Periodic.leftProduct (F (g t) (Energy.phase 1 (g t) t) t ∘ phases h x) q).trace = 0 := by
    filter_upwards [hz] with t hzt
    rw [trace_F hq hη,hx,hc,hzt,sub_zero]
  obtain ⟨D,E,V,hC,htr⟩ := Periodic.exists_laurent_cycle (z := z) (x := phases h x)
    (G := N (g k) (Energy.phase 1 (g k) k) k) he hδ ht hinv hzero
  exact exists_response (p := phases h x) (J := (Energy.chart 1).velocity (g k) k d)
    hq hC hr.1.1 hr.1.2 htr hp hw (fun j => (phases_pow hη x j).trans hx)


end CriticalAMO.Wronskian
