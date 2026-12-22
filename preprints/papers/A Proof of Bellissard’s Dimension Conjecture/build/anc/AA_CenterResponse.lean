module

public import AA_AngleChart
import Mathlib.Tactic.LinearCombination

/-! # A frequency-independent horizontal response on the real surface

The scaled horizontal jet H is regular even across k = 0.  A single
constant covariance test replaces the square of the output's second
component by the input's second component, after averaging. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet.Response
open ConePositive ConeLimit ConeLift ConeBridge Matrix MeasureTheory
open Tangent (Jet Mat paramJet horizontal c0 p0 q0)
open Complex (I)
open scoped ComplexConjugate

variable {e k h : ℝ} {s : ℂ}

def beta (e : ℝ) (s : ℂ) (k : ℝ) : ℂ :=
  -((e:ℂ)*(I*k) + 2*s*(1-(I*k)^2))

def H (e : ℝ) (s : ℂ) (k : ℝ) : Jet :=
  paramJet s (I*k) (beta e s k) (s*(I*k)) 0

def X (k : ℝ) : Mat := !![-I*k, 0; -1, 0]
def Y (k : ℝ) : Mat := !![-I*k, 1; 0, 0]

def weight (k : ℝ) : ℝ := 2 * r k ^ 2 * (r k + 1)

theorem weight_ge (k : ℝ) : 4 ≤ weight k := by
  have hh : r k ^ 2 = 1+k^2 := Real.sq_sqrt (by positivity)
  have hr : 1 ≤ r k := by nlinarith [r_pos k, sq_nonneg k]
  unfold weight
  nlinarith [sq_nonneg k, mul_nonneg (sq_nonneg k) (r_pos k).le]

private theorem x_form {x y : ℂ} (hv : RealPlane k x y) :
    (rankJ x y * X k).trace = (r k:ℂ) * ↑‖x‖^2 := by
  rw [← Complex.mul_conj']
  simp [rankJ, X, trace_fin_two]
  linear_combination x * hv.1

private theorem y_form {x y : ℂ} (hv : RealPlane k x y) :
    (rankJ x y * Y k).trace = (r k:ℂ) * ↑‖y‖^2 := by
  rw [← Complex.mul_conj']
  simp [rankJ, Y, trace_fin_two]
  linear_combination y * hv.2

theorem frame_sum (k : ℝ) (d : Dir) :
    (atom k u v d * X k).trace + (atom k u v d * Y k).trace = weight k := by
  have hd : (u d : ℂ)^2 + (v d : ℂ)^2 = 1 := by exact_mod_cast unit d
  have hr := r_sq k
  unfold atom rankJ X Y weight fx
  push_cast
  simp [trace_fin_two]
  linear_combination 2*(r k:ℂ)^2*(r k+1)*hd -
    ((2*(r k:ℂ)+1)*((u d:ℂ)^2+(v d:ℂ)^2) + 2*I*k*u d*v d)*hr

theorem H_angle (hk : k ≠ 0) (e : ℝ) (s : ℂ) (hs : s ≠ 0) :
    H e s k = (k:ℂ) • horizontal e s (I*k) := by
  have ht : I*(k:ℂ) ≠ 0 := by simp [hk]
  have hb : (k:ℂ) * (-((e:ℂ)*(I*k)+2*s*(1-(I*k)^2))*I*s / (s*(I*k))) =
      beta e s k := by
    unfold beta
    field_simp
  simp [H, horizontal, ht, paramJet]
  repeat' first | constructor | linear_combination -hb | ring

private theorem eval_smul (D : Jet) (c : ℂ) (a : Circle) :
    eval z (c • D) a = c • eval z D a := by
  simp only [eval, ConePairing.laurent, Prod.smul_fst, Prod.smul_snd, smul_sub]
  rw [smul_comm c (z a), smul_comm c (z a)⁻¹]

private theorem eval_sub (D E : Jet) (a : Circle) :
    eval z (D - E) a = eval z D a - eval z E a := by
  simp only [eval, ConePairing.laurent, Prod.fst_sub, Prod.snd_sub, smul_sub]
  abel

private theorem inv_eq (e k : ℝ) (s : ℂ) (a : Circle) :
    N e s k a = invAt e s (I*k) a := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [N, inverse, ConePairing.laurent, c0, p0, q0, z, trace_fin_two, invAt] <;> ring

theorem rank_H {x y : ℂ} (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hv : RealPlane k x y) (a : Circle) :
    (rankJ x y * (N e s k a * eval z (H e s k) a)).trace =
      (r k:ℂ) * (↑‖wave s (I*k) a x y‖^2 + ↑‖x‖^2) := by
  rw [inv_eq]
  by_cases hk : k = 0
  · subst k
    have hs' : s^2 = 1 := by simpa [sub_eq_zero] using hS
    have hx : x = conj x := by simpa [r] using hv.1
    have hx' : (↑‖x‖:ℂ)^2 = x^2 := by rw [← Complex.mul_conj', ← hx, sq]
    simp [H, beta, eval, paramJet, ConePairing.laurent, invAt, rankJ, wave,
      hs, hx', r, trace_fin_two]
    linear_combination 2*x^2*hs'
  · have ht : I*(k:ℂ) ≠ 0 := by simp [hk]
    have he : eval z (horizontal e s (I*k)) a = ConePositive.deriv e s (I*k) := by
      simp [eval, horizontal, ht, paramJet, ConePairing.laurent, ConePositive.deriv]
    rw [H_angle hk e s (norm_ne_zero_iff.mp (by rw [hs]; exact one_ne_zero)), eval_smul,
      he, Matrix.mul_smul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    exact rank_identity hk hs (Circle.norm_coe a) rfl hS hv

open PositiveCycle

def pair (e : ℝ) (s : ℂ) (k : ℝ) (D : Jet) (p : Circle × Dir) : ℂ :=
  (atom k u v p.2 * (N e s k p.1 * eval z D p.1)).trace

def transported (e : ℝ) (s : ℂ) (k : ℝ) (p : Circle × Dir) : ℂ :=
  (atom k u v p.2 * (N e s k p.1 * Y k * F e s k p.1)).trace

def input (k : ℝ) (p : Circle × Dir) : ℂ := (atom k u v p.2 * Y k).trace

private theorem output {x y : ℂ} (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (hv : RealPlane k x y) (a : Circle) :
    (rankJ x y * (N e s k a * Y k * F e s k a)).trace =
      (r k:ℂ) * ↑‖wave s (I*k) a x y‖^2 := by
  have hp : Preserves k (F e s k a) :=
    preserves_laurent (z := z) (a := a) hs rfl hS (by simp) (Circle.norm_coe a)
  have hd : (F e s k a).det = 1 :=
    det_laurent (z := z) (a := a) hS (Circle.coe_ne_zero a)
  have hn : N e s k a * F e s k a = 1 :=
    (inverse_products (z := z) (x := a) hS (Circle.coe_ne_zero _)).1
  have he : F e s k a 1 0 * x + F e s k a 1 1 * y = -wave s (I*k) a x y := by
    simp [F, ConePairing.laurent, z, c0, p0, q0, wave]
    ring
  rw [← Matrix.mul_assoc, trace_mul_comm _ (F e s k a), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, rank_transport hd hn, y_form (hp x y hv), he, norm_neg]

/-- The scaled horizontal response is a positive constant plus a
single coboundary, valid at every phase, even on the Harper slice. -/
theorem pair_H (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) (p : Circle × Dir) :
    pair e s k (H e s k) p =
      weight k + (transported e s k p - input k p) := by
  have hv := frame_real k (u p.2) (v p.2)
  rw [← frame_sum k p.2]
  unfold pair transported input atom
  rw [rank_H hs hS hv, output hs hS hv, x_form hv]
  ring

private theorem ct_atom : Continuous (fun p : ℝ × Dir => atom p.1 u v p.2) := by
  have hu := cu
  have hv := cv
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [atom, rankJ, fx, r] <;> fun_prop

private theorem ct_input (k : ℝ) : Continuous (input k) :=
  ((ct_atom.comp (continuous_const.prodMk continuous_snd)).matrix_mul
    (continuous_const (y := Y k))).matrix_trace

private theorem ct_inv : Continuous (fun p : ℝ × ℂ × ℝ × Circle =>
    N p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  simp_rw [inv_eq]
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [invAt] <;>
    fun_prop (disch := intro p; exact Circle.coe_ne_zero _)

private theorem ct_eval : Continuous (fun p : Jet × Circle => eval z p.1 p.2) := by
  have hz : Continuous (fun p : Jet × Circle => z p.2) := continuous_subtypeVal.comp continuous_snd
  exact (continuous_fst.fst.sub (hz.smul continuous_fst.snd.fst)).sub
    ((hz.inv₀ (fun _ => Circle.coe_ne_zero _)).smul continuous_fst.snd.snd)

theorem ct_pair {P : Type*} [TopologicalSpace P] {E K : P → ℝ} {S : P → ℂ}
    {D : P → Jet} {a : P → Circle × Dir}
    (he : Continuous E) (hs : Continuous S) (hk : Continuous K)
    (hd : Continuous D) (ha : Continuous a) :
    Continuous (fun p => pair (E p) (S p) (K p) (D p) (a p)) :=
  ((ct_atom.comp (hk.prodMk ha.snd)).matrix_mul
    ((ct_inv.comp (he.prodMk (hs.prodMk (hk.prodMk ha.fst)))).matrix_mul
      (ct_eval.comp (hd.prodMk ha.fst)))).matrix_trace

variable {μ : ProbabilityMeasure (Circle × Dir)}

private theorem pair_int (e : ℝ) (s : ℂ) (k : ℝ) (D : Jet) :
    Integrable (pair e s k D) (μ : Measure (Circle × Dir)) :=
  (ct_pair (E := fun _ => e) (S := fun _ => s) (K := fun _ => k) (D := fun _ => D)
    continuous_const continuous_const continuous_const continuous_const
    continuous_id).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

open Joint

/-- No condition on the rotation number is needed: the transport
test uses the constant function 1. -/
theorem mean_H {D : Jet} (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hw : Witness μ k u v (rot h) (F e s k) (N e s k) (eval z D)) :
    (∫ p, pair e s k (H e s k) p ∂(μ : Measure (Circle × Dir))) = weight k := by
  have ht : (∫ p, transported e s k p ∂(μ : Measure (Circle × Dir))) =
      ∫ p, input k p ∂(μ : Measure (Circle × Dir)) := by
    simpa [transported, input] using hw.transport 1 (Y k)
  have hi : Integrable (input k) (μ : Measure (Circle × Dir)) :=
    (ct_input k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (p : Circle × Dir) : transported e s k p =
      pair e s k (H e s k) p - (weight k:ℂ) + input k p := by
    rw [pair_H hs hS]
    ring
  simp_rw [he] at ht
  have hiH := pair_int (μ := μ) e s k (H e s k)
  have hi' : Integrable (fun p => pair e s k (H e s k) p - (weight k:ℂ))
      (μ : Measure (Circle × Dir)) := hiH.sub (integrable_const _)
  rw [integral_add hi' hi,
    integral_sub hiH (integrable_const _), integral_const, probReal_univ, one_smul] at ht
  linear_combination ht

theorem slope_eq {D V : Jet} {b : ℂ} {d : ℝ}
    (hs : ‖s‖ = 1) (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (hw : Witness μ k u v (rot h) (F e s k) (N e s k) (eval z D))
    (hD : b • (D - V) = (d:ℂ) • H e s k) :
    (d:ℂ) * weight k = -b * ∫ p, pair e s k V p ∂(μ : Measure (Circle × Dir)) := by
  have he (p : Circle × Dir) : (d:ℂ) * pair e s k (H e s k) p =
      b * (pair e s k D p - pair e s k V p) := by
    have ht := congrArg (fun G : Jet => pair e s k G p) hD.symm
    simpa only [pair, eval_smul, eval_sub, Matrix.mul_smul, Matrix.mul_sub,
      trace_smul, trace_sub, smul_eq_mul] using ht
  have hp : (∫ p, pair e s k D p ∂(μ : Measure (Circle × Dir))) = 0 := hw.pairing
  rw [← mean_H hs hS hw, ← integral_const_mul]
  simp_rw [he]
  rw [integral_const_mul, integral_sub (pair_int _ _ _ _) (pair_int _ _ _ _), hp]
  ring

theorem slope_bound {D V : Jet} {b : ℂ} {d L : ℝ}
    (hs : ‖s‖ = 1) (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0)
    (ha : accepts h e s k D) (hD : b • (D - V) = (d:ℂ) • H e s k)
    (hb : ∀ p, ‖b * pair e s k V p‖ ≤ L) : 4 * |d| ≤ L := by
  obtain ⟨μ, hw⟩ := ha
  have he := slope_eq hs hS hw hD
  rw [← integral_const_mul] at he
  have hn : ∀ᵐ p ∂(μ : Measure (Circle × Dir)), ‖-b * pair e s k V p‖ ≤ L :=
    ae_of_all _ fun p => by rw [neg_mul, norm_neg]; exact hb p
  have hi := norm_integral_le_of_norm_le_const hn
  have hw' := weight_ge k
  rw [← he, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight k by linarith), probReal_univ, mul_one] at hi
  nlinarith [mul_le_mul_of_nonneg_right hw' (abs_nonneg d)]

end CriticalAMO.RotationJet.Response
