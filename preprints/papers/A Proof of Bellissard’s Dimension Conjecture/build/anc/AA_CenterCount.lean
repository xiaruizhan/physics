module

public import AA_CenterPolynomial
public import AA_CenterFlux
public import AA_CenterSimple
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Exact number of real centers at every rational frequency

The degree bound, exclusion of nonphysical roots and horizontal
simplicity are independent inputs. No finite unitary model is used.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Periodic Polynomial RotationJet Finset
open Tangent (c0 p0 q0)
open Complex (I)

variable {q : ℕ} {r k : ℝ} {p : ℂ[X]} {s : ℂ}

private theorem derivative_ne {x : ℝ} {S : ℝ → ℂ} {ds d : ℂ}
    (hS : HasDerivAt S ds x) (hd : d ≠ 0)
    (hp : HasDerivAt (fun y => p.eval (S y)) d x) :
    p.derivative.eval (S x) ≠ 0 := by
  intro he
  have hh := (p.hasDerivAt (S x)).scomp x hS
  exact hd (by rw [hp.unique hh, he, smul_zero])

private theorem simple_roots (hne : p ≠ 0)
    (hs : ∀ z : ℂ, p.eval z = 0 → p.derivative.eval z ≠ 0) :
    ∃ U : Finset ℂ, U.card = p.natDegree ∧ ∀ z, z ∈ U ↔ p.eval z = 0 := by
  classical
  have hn : p.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra! h
    obtain ⟨h₀, h₁⟩ := (one_lt_rootMultiplicity_iff_isRoot hne).mp h
    exact hs z h₀ h₁
  refine ⟨p.roots.toFinset, ?_, fun z => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup hn, IsAlgClosed.card_roots_eq_natDegree]
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot]

/-- The q Harper centers are all real and distinct. This includes
period one and either choice of the chart sign. -/
theorem harper_centers (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hs : s^2 = 1) :
    ∃ U : Finset ℝ, U.card = q ∧ ∀ x : ℝ, x ∈ U ↔ center (root r) q x s 0 = 0 := by
  obtain ⟨p, hp, hm, he⟩ := harper_polynomial hq hη s
  have hs' : ‖s‖ = 1 := by rcases sq_eq_one_iff.mp hs with hh | hh <;> simp [hh]
  have hd (z : ℂ) (hz : p.eval z = 0) : p.derivative.eval z ≠ 0 := by
    rw [he] at hz
    have hr := center_harper_real hq hη hs hz
    obtain ⟨d, hne, hD⟩ := center_simple_harper (e := z.re) hq hη hs' hs (by rwa [hr])
    rw [← hr]
    refine derivative_ne (p := p) (S := fun x => x) (hasDerivAt_id' z.re).ofReal_comp hne ?_
    simpa only [he] using hD
  obtain ⟨U, hU, hu⟩ := simple_roots hm.ne_zero hd
  have hreal (z : ℂ) (hz : z ∈ U) : (z.re:ℂ) = z :=
    center_harper_real hq hη hs ((he z).symm.trans ((hu _).mp hz))
  refine ⟨U.image Complex.re, ?_, fun x => ?_⟩
  · rw [card_image_of_injOn, hU, hp]
    intro z hz w hw heq
    exact (hreal z hz).symm.trans ((congrArg Complex.ofReal heq).trans (hreal w hw))
  · rw [mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [hreal z hz, ← he]
      exact (hu z).mp hz
    · intro hx
      exact ⟨x, (hu _).mpr ((he _).trans hx), Complex.ofReal_re x⟩

theorem center_neg {η : ℂ} (hq : 0 < q) (hη : IsPrimitiveRoot η q) (e s t : ℂ) :
    center η q (-e) (-s) t = (-1)^q * center η q e s t := by
  let x : ℂ := centerPhase q
  have hn : x ≠ 0 := Circle.coe_ne_zero _
  have he : step (c0 (-e) (-s) t) (p0 t) (q0 t) η x =
      fun j => -step (c0 e s t) (p0 t) (q0 t) η (-x) j := by
    ext j a b
    fin_cases a <;> fin_cases b <;>
      simp [step_eq, c0, p0, q0] <;> ring
  have hx : x^q + (x^q)⁻¹ = 0 := by
    rw [show x^q = I from centerPhase_pow hq, Complex.inv_I, add_neg_cancel]
  have hx' : (-x)^q + ((-x)^q)⁻¹ = 0 := by
    rw [show -x = (-1:ℂ)*x by ring, mul_pow]
    rcases neg_one_pow_eq_or ℂ q with h | h <;> simp [h, ← neg_add, hx]
  have hh := congrArg (fun M => (leftProduct M q).trace) he
  change (leftProduct (step _ _ _ _ _) q).trace =
    (leftProduct (fun j => -step _ _ _ _ _ j) q).trace at hh
  rw [leftProduct_neg, Matrix.trace_smul, smul_eq_mul, trace_laurent hq hη hn,
    trace_laurent hq hη (neg_ne_zero.mpr hn), hx, hx', sub_zero, sub_zero] at hh
  exact hh

def angleCenter (r : ℝ) (q : ℕ) (k x : ℝ) : Prop :=
  center (root r) q (Angle.energy x k) (Angle.phase x) (I*k) = 0

private theorem phase_root_iff (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hk : k ≠ 0)
    (h0 : p.eval 0 ≠ 0)
    (he : ∀ e s, e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0 →
      p.eval s = (s*(I*k))^q * center (root r) q e s (I*k)) (s : ℂ) :
    p.eval s = 0 ↔ ∃ x, Angle.phase x = s ∧ angleCenter r q k x := by
  constructor
  · intro hz
    have hs : s ≠ 0 := fun h => h0 (h ▸ hz)
    let t : ℂ := I*k
    have hn : s*t ≠ 0 := mul_ne_zero hs (by simp [t, hk])
    let e := -((1-t^2)*(s^2-1))/(s*t)
    have hS : e*s*t+(1-t^2)*(s^2-1) = 0 := by
      rw [mul_assoc, show e * (s*t) = _ from div_mul_cancel₀ _ hn, neg_add_cancel]
    have hc : center (root r) q e s t = 0 :=
      (mul_eq_zero.mp ((he e s hS).symm.trans hz)).resolve_left (pow_ne_zero _ hn)
    obtain ⟨x, hx, hE⟩ := center_angle hq hη hk hS hc
    exact ⟨x, hx, by unfold angleCenter; rw [hx, hE]; exact hc⟩
  · rintro ⟨x, rfl, hx⟩
    rw [he (Angle.energy x k) (Angle.phase x) (Angle.surface hk x).2]
    exact mul_eq_zero_of_right _ hx

/-- Exactly 2q phases on the unit circle before identifying opposite
phases. Membership never depends on choosing a branch of arg. -/
theorem phase_centers (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hk : k ≠ 0) :
    ∃ U : Finset ℂ, U.card = 2*q ∧
      (∀ s, s ∈ U ↔ ∃ x, Angle.phase x = s ∧ angleCenter r q k x) ∧
      (∀ s ∈ U, -s ∈ U) := by
  have hne : (I*(k:ℂ))^2 ≠ 1 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
    exact_mod_cast (show -(k^2) ≠ 1 by nlinarith [sq_nonneg k])
  obtain ⟨p, hdeg, _, hval, he⟩ := phase_polynomial hq hη hne
  have h0 : p.eval 0 ≠ 0 := hval.trans_ne (pow_ne_zero _ (sub_ne_zero.mpr hne.symm))
  have hp : p ≠ 0 := by intro hz; simp [hz] at h0
  have hmem := phase_root_iff hq hη hk h0 he
  have hd (s : ℂ) (hz : p.eval s = 0) : p.derivative.eval s ≠ 0 := by
    obtain ⟨x, rfl, hx⟩ := (hmem s).mp hz
    obtain ⟨d, hne', hD⟩ := center_simple_angle hq hη hk hx
    have hS := Angle.phase_deriv (hasDerivAt_id' x)
    have hF := ((hS.mul_const (I*(k:ℂ))).pow q).mul hD
    have heval (y : ℝ) : p.eval (Angle.phase y) =
        (Angle.phase y*(I*k))^q * center (root r) q (Angle.energy y k) (Angle.phase y) (I*k) :=
      he _ _ (Angle.surface hk y).2
    have hder : HasDerivAt (fun y => p.eval (Angle.phase y))
        ((Angle.phase x*(I*k))^q * d) x := by
      unfold angleCenter at hx
      simpa only [heval, Pi.pow_apply, Pi.mul_apply, hx, mul_zero, zero_add] using! hF
    exact derivative_ne hS (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (Angle.phase_ne x)
      (by simp [hk]))) hne') hder
  obtain ⟨U, hU, hu⟩ := simple_roots hp hd
  refine ⟨U, hU.trans hdeg, fun s => (hu s).trans (hmem s), ?_⟩
  intro s hs
  obtain ⟨x, rfl, hx⟩ := (hmem s).mp ((hu s).mp hs)
  have hS := (Angle.surface hk x).2
  have hS' : -(Angle.energy x k : ℂ)*(-Angle.phase x)*(I*k)+
      (1-(I*k)^2)*((-Angle.phase x)^2-1) = 0 := by
    rw [neg_mul_neg, neg_sq]
    exact hS
  unfold angleCenter at hx
  rw [hu, he _ _ hS', center_neg hq hη, hx, mul_zero, mul_zero]

/-- Exactly q distinct centers in the physical phase variable `-s²`.
The antipodal involution has no fixed point on the phase roots. -/
theorem angle_centers (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (hk : k ≠ 0) :
    ∃ W : Finset ℂ, W.card = q ∧ ∀ w,
      w ∈ W ↔ ∃ x, -(Angle.phase x)^2 = w ∧ angleCenter r q k x := by
  classical
  obtain ⟨U, hU, hu, hneg⟩ := phase_centers hq hη hk
  let f : ℂ → ℂ := fun s => -s^2
  refine ⟨U.image f, ?_, fun w => ?_⟩
  · have hf (w : ℂ) (hw : w ∈ U.image f) : (U.filter (fun a => f a = w)).card = 2 := by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp hw
      have hn : s ≠ -s := by
        obtain ⟨x, rfl, _⟩ := (hu s).mp hs
        intro hh
        apply Angle.phase_ne x
        linear_combination hh / 2
      have he : U.filter (fun a => f a = f s) = {s, -s} := by
        ext a
        simp only [mem_filter, f, neg_inj, sq_eq_sq_iff_eq_or_eq_neg, mem_insert,
          mem_singleton]
        refine ⟨And.right, fun h => ⟨?_, h⟩⟩
        rcases h with rfl | rfl
        · exact hs
        · exact hneg _ hs
      rw [he, card_pair hn]
    have hp := card_eq_sum_card_image f U
    rw [hU, sum_congr rfl hf, sum_const, nsmul_eq_mul, Nat.cast_id] at hp
    omega
  · rw [mem_image]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, rfl, hx⟩ := (hu s).mp hs
      exact ⟨x, rfl, hx⟩
    · rintro ⟨x, rfl, hx⟩
      exact ⟨_, (hu _).mpr ⟨x, rfl, hx⟩, rfl⟩

end CriticalAMO.Chambers
