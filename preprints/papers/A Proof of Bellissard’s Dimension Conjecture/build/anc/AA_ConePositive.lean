module

public import AA_ConeBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Nonzero horizontal response for positive covariant measures (K4)

We use the real structure of the standard complex Laurent frame. Positive
densities are sums of two real rank-one contributions times the area form.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConePositive

open Matrix MeasureTheory ConeBridge
open Tangent (Mat c0 p0 q0 horizontal)
open ConePairing (Density Covariant laurent Test)
open scoped ComplexConjugate

def r (k : ℝ) := Real.sqrt (1 + k^2)

theorem r_pos (k : ℝ) : 0 < r k := by unfold r; positivity

theorem r_sq (k : ℝ) : (r k : ℂ)^2 = 1 - (Complex.I * (k : ℂ))^2 := by
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, r, Real.sq_sqrt (by positivity)]
  simp

/-- The real form C·conj(v) = r v, equivalently (1 - t·swap) v = r·conj(v). -/
def RealPlane (k : ℝ) (x y : ℂ) : Prop :=
  x - Complex.I * k * y = r k * conj x ∧ y - Complex.I * k * x = r k * conj y

/-- Both coordinates of the explicit real frame Fₖ from (W3). -/
def fx (k u v : ℝ) : ℂ := (r k + 1 : ℂ) * u + Complex.I * k * v

theorem frame_real (k u v : ℝ) : RealPlane k (fx k u v) (fx k v u) := by
  have h : (r k : ℂ)^2 = 1 + (k : ℂ)^2 := by simp [r_sq, mul_pow]
  simp [RealPlane, fx]
  constructor
  · linear_combination - (u : ℂ) * h - (k : ℂ)^2 * u * Complex.I_sq
  · linear_combination - (v : ℂ) * h - (k : ℂ)^2 * v * Complex.I_sq

/-- vvᵀJ in the complex frame. -/
def rankJ (x y : ℂ) : Mat := !![x*y, -x^2; y^2, -x*y]

def Positive (k : ℝ) (A : Mat) : Prop :=
  ∃ x y u v : ℂ, RealPlane k x y ∧ RealPlane k u v ∧ A = rankJ x y + rankJ u v

theorem positive_frame (k a b c d : ℝ) :
    Positive k (rankJ (fx k a b) (fx k b a) + rankJ (fx k c d) (fx k d c)) :=
  ⟨_, _, _, _, frame_real _ _ _, frame_real _ _ _, rfl⟩

def invAt (e s t z : ℂ) : Mat :=
  !![s*t, -s-t*z⁻¹; s+t*z, e-s*t-z-z⁻¹]

def deriv (e s t : ℂ) : Mat :=
  !![-(e*t+2*s*(1-t^2))*Complex.I*s/(s*t) - Complex.I*s*t, Complex.I*s;
    -Complex.I*s, Complex.I*s*t]

private theorem rank_response (N D : Mat) (x y : ℂ) :
    (rankJ x y * (N * D)).trace =
    (y * N 0 0 - x * N 1 0) * (D 0 0 * x + D 0 1 * y) +
    (y * N 0 1 - x * N 1 1) * (D 1 0 * x + D 1 1 * y) := by
  simp [trace_fin_two, rankJ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
  ring

private theorem unit_mul {s : ℂ} (h : ‖s‖ = 1) : s * conj s = 1 := by
  rw [Complex.mul_conj', h]; simp

private theorem unit_ne {s : ℂ} (h : ‖s‖ = 1) : s ≠ 0 :=
  norm_ne_zero_iff.mp (h ▸ one_ne_zero)

private theorem unit_inv {s : ℂ} (h : ‖s‖ = 1) : s⁻¹ = conj s :=
  inv_eq_of_mul_eq_one_right (unit_mul h)

def wave (s t z x y : ℂ) := s * (x - t*y) + t*z*x

private theorem algebra (e s t z x y : ℂ) (hs : s ≠ 0) (ht : t ≠ 0) (hz : z ≠ 0)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) :
    t * (rankJ x y * (invAt e s t z * deriv e s t)).trace =
    Complex.I * (wave s t z x y *
      ((e*t + s*(1-t^2))*x - t*z⁻¹*(x-t*y)) + x*(x-t*y)) := by
  let D := deriv e s t
  have hd : t * D 0 0 = -(e*t+2*s*(1-t^2))*Complex.I - Complex.I*s*t^2 := by
    simp [D, deriv]
    field_simp
  rw [rank_response, mul_add, mul_left_comm t, mul_add t, ← mul_assoc t,
    show t * deriv e s t 0 0 = _ from hd]
  simp [invAt, deriv, wave]
  linear_combination Complex.I * x * (x-t*y) * h +
    Complex.I * x * (x-t*y) * t^2 * mul_inv_cancel₀ hz

variable {k : ℝ} {e s t z x y : ℂ}

private theorem ik_ne (hk : k ≠ 0) : Complex.I * (k : ℂ) ≠ 0 :=
  mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hk)

/-- Exact signed derivative identity. The quantity `wave` is the negative
second component of Mv. -/
theorem rank_identity (hk : k ≠ 0) (hs : ‖s‖ = 1) (hz : ‖z‖ = 1)
    (ht : t = Complex.I * k) (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hv : RealPlane k x y) :
    k * (rankJ x y * (invAt e s t z * deriv e s t)).trace =
      (r k : ℂ) * (↑‖wave s t z x y‖^2 + ↑‖x‖^2) := by
  have he : e*t + s*(1-t^2) = (r k : ℂ)^2 * conj s := by
    apply mul_left_cancel₀ (unit_ne hs)
    rw [r_sq, ← ht]
    linear_combination h - (1-t^2) * unit_mul hs
  have hv' : x - t*y = r k * conj x := ht.symm ▸ hv.1
  have hw : (e*t+s*(1-t^2))*x - t*z⁻¹*(x-t*y) = (r k : ℂ) * conj (wave s t z x y) := by
    rw [he, unit_inv hz, wave, hv', ht]
    simp
    ring
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [← mul_assoc, ← ht, algebra _ _ _ _ _ _ (unit_ne hs) (ht ▸ ik_ne hk)
    (unit_ne hz) h, hw, hv', ← Complex.mul_conj', ← Complex.mul_conj']
  ring

private theorem rank_sign (hk : k ≠ 0) (hs : ‖s‖ = 1) (hz : ‖z‖ = 1)
    (ht : t = Complex.I * k) (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hv : RealPlane k x y) :
    let p := ((k : ℂ) * (rankJ x y * (invAt e s t z * deriv e s t)).trace).re
    0 ≤ p ∧ (p = 0 → rankJ x y = 0) := by
  dsimp only
  rw [rank_identity hk hs hz ht h hv, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.ofReal_re]
  constructor
  · exact mul_nonneg (r_pos k).le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  intro hp
  have hadd := (mul_eq_zero.mp hp).resolve_left (r_pos k).ne'
  have hx : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hadd).2)
  have hy : y = 0 := by simpa [hx, ik_ne hk] using hv.1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankJ, hx, hy]

theorem positive_sign {A : Mat} (hk : k ≠ 0) (hs : ‖s‖ = 1) (hz : ‖z‖ = 1)
    (ht : t = Complex.I * k) (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hp : Positive k A) :
    let p := ((k : ℂ) * (A * (invAt e s t z * deriv e s t)).trace).re
    0 ≤ p ∧ (p = 0 → A = 0) := by
  obtain ⟨x,y,u,v,h₁,h₂,rfl⟩ := hp
  obtain ⟨p₁,e₁⟩ := rank_sign hk hs hz ht h h₁
  obtain ⟨p₂,e₂⟩ := rank_sign hk hs hz ht h h₂
  simp only [add_mul, trace_add, mul_add, Complex.add_re]
  refine ⟨add_nonneg p₁ p₂, fun he => ?_⟩
  obtain ⟨h₃,h₄⟩ := (add_eq_zero_iff_of_nonneg p₁ p₂).mp he
  rw [e₁ h₃, e₂ h₄, add_zero]

private theorem real_sq (hw : x = conj x) : x^2 = (↑‖x‖ : ℂ)^2 := by
  rw [← Complex.mul_conj', ← hw, sq]

/-- At t=0 the horizontal response sees only the first component.
Equality leaves a nonnegative multiple of the vertical rank-one matrix. -/
theorem harper_sign {A : Mat} (hp : Positive 0 A) :
    0 ≤ (-A 0 1).re ∧ ((-A 0 1).re = 0 →
      A 0 0 = 0 ∧ A 0 1 = 0 ∧ A 1 1 = 0 ∧ 0 ≤ (A 1 0).re ∧ ((A 1 0).re = 0 → A = 0)) := by
  obtain ⟨x,y,u,v,h₁,h₂,rfl⟩ := hp
  simp [RealPlane, r] at h₁ h₂
  have hW (w a : ℂ) (hw : w = conj w) (ha : a = conj a) :
      (w^2 + a^2).re = ‖w‖^2 + ‖a‖^2 := by
    rw [real_sq hw, real_sq ha, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_add, Complex.ofReal_re]
  have he : (-(rankJ x y + rankJ u v) 0 1).re = ‖x‖^2 + ‖u‖^2 := by
    simpa [rankJ, add_comm] using hW x u h₁.1 h₂.1
  rw [he]
  refine ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), fun h => ?_⟩
  obtain ⟨hx, hu⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h
  have hx' : x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  have hu' : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hu)
  have hv : ((rankJ x y + rankJ u v) 1 0).re = ‖y‖^2 + ‖v‖^2 := hW y v h₁.2 h₂.2
  rw [hv]
  refine ⟨by simp [rankJ, hx', hu'], by simp [rankJ, hx', hu'], by simp [rankJ, hx', hu'],
    add_nonneg (sq_nonneg _) (sq_nonneg _), fun h' => ?_⟩
  obtain ⟨hy, hv'⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h'
  have hy' : y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy)
  have hv'' : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv')
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rankJ, hx', hu', hy', hv'']

variable {α : Type*} [MeasurableSpace α] {T : α → α} {ζ : α → ℂ}
    {η : ℂ} {A N : α → Mat} {μ : Measure α} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem ae_re_zero {f : α → ℂ} (hf : Integrable f μ)
    (hf₀ : ∀ᵐ a ∂μ, 0 ≤ (f a).re) (h : (∫ a, f a ∂μ) = 0) :
    ∀ᵐ a ∂μ, (f a).re = 0 := by
  have hi : (∫ a, RCLike.re (f a) ∂μ) = 0 := by rw [integral_re hf, h]; simp
  exact (integral_eq_zero_iff_of_nonneg_ae hf₀ hf.re).mp hi

private theorem inverse_at (b : Base ζ T η (c0 e s t) (p0 t) (q0 t) N)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) (a : α) : N a = invAt e s t (ζ a) := by
  rw [b.inverse_form h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c0, p0, q0, trace_fin_two, invAt] <;> ring

omit [MeasurableSpace α] in
private theorem eval_horizontal (ζ : α → ℂ) (ht : t ≠ 0) (a : α) :
    eval ζ (horizontal e s t) a = deriv e s t := by
  simp [eval, horizontal, ht, Tangent.paramJet, laurent, deriv]

omit [MeasurableSpace α] in
private theorem harper_response (ζ : α → ℂ) (a : α) (D : Mat) :
    (D * (invAt e s 0 (ζ a) * eval ζ (horizontal e s 0) a)).trace = s * D 0 1 := by
  simp [eval, horizontal, Tangent.paramJet, laurent, invAt, trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  ring

omit [MeasurableSpace α] in
private theorem harper_transport (ζ : α → ℂ) (a : α) {D : Mat} (hs : s^2 = 1)
    (h₀ : D 0 0 = 0) (h₁ : D 0 1 = 0) (h₂ : D 1 1 = 0) :
    -(laurent ζ (c0 e s 0) (p0 0) (q0 0) a * D * invAt e s 0 (ζ a)) 0 1 = D 1 0 := by
  simp [laurent, c0, p0, q0, invAt, Matrix.mul_apply, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two, h₀, h₁, h₂]
  linear_combination D 1 0 * hs

/-- Away from the Harper slice no covariance is needed for nonvanishing. -/
theorem horizontal_ne_zero_off (b : Base ζ T η (c0 e s t) (p0 t) (q0 t) N)
    (hs : ‖s‖ = 1) (hk : k ≠ 0) (ht : t = Complex.I * k)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hA : Density A)
    (hp : ∀ᵐ a ∂μ, Positive k (A a)) (hn : ¬ A =ᵐ[μ] 0) :
    L μ b hA (horizontal e s t) ≠ 0 := by
  intro hz
  let f := fun a => (A a * (N a * eval ζ (horizontal e s t) a)).trace
  have hf : Integrable f μ := (hA.mul (b.hN.mul (b.eval _))).trace.integrable μ
  have h₀ : (∫ a, (k : ℂ) * f a ∂μ) = 0 := by
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ hz
  have hsign : ∀ᵐ a ∂μ, 0 ≤ ((k : ℂ) * f a).re ∧
      (((k : ℂ) * f a).re = 0 → A a = 0) := by
    filter_upwards [hp] with a ha
    dsimp only [f]
    rw [inverse_at b h, eval_horizontal ζ (ht ▸ ik_ne hk)]
    exact positive_sign hk hs (b.hu a) ht h ha
  have he := ae_re_zero (hf.const_mul (k : ℂ)) (hsign.mono fun _ ha => ha.1) h₀
  exact hn (hsign.and he |>.mono fun _ ha => ha.1.2 ha.2)

/-- At t=0 the only invisible line is vertical. Its image is horizontal,
so the same vanishing integral applied to the transported density rules it out. -/
theorem horizontal_ne_zero_harper (b : Base ζ T η (c0 e s 0) (p0 0) (q0 0) N)
    (hs : s^2 = 1) (hA : Density A)
    (ca : Covariant T (laurent ζ (c0 e s 0) (p0 0) (q0 0)) N μ A)
    (hp : ∀ᵐ a ∂μ, Positive 0 (A a)) (hn : ¬ A =ᵐ[μ] 0) :
    L μ b hA (horizontal e s 0) ≠ 0 := by
  intro hz
  have h : e*s*0 + (1-(0 : ℂ)^2)*(s^2-1) = 0 := by simp [hs]
  have hs' : s ≠ 0 := by intro he; simp [he] at hs
  rw [L_apply] at hz
  simp only [inverse_at b h, harper_response, integral_const_mul] at hz
  have hm := (mul_eq_zero.mp hz).resolve_left hs'
  have h₁ : ∀ᵐ a ∂μ, (-A a 0 1).re = 0 := by
    refine ae_re_zero (f := fun a => -A a 0 1) ((hA 0 1).integrable μ).neg
      (hp.mono fun a ha => (harper_sign ha).1) ?_
    rw [integral_neg, hm, neg_zero]
  let B := ConePairing.conj (laurent ζ (c0 e s 0) (p0 0) (q0 0)) N A
  have hB : Density B := hA.conj (b.dense _ _ _) b.hN
  have ht : (∫ a, B a 0 1 ∂μ) = 0 := by
    exact (congrArg (fun D : Mat => D 0 1) (mi_conj ca)).trans hm
  have h₂ : ∀ᵐ a ∂μ, 0 ≤ (-B a 0 1).re ∧ ((-B a 0 1).re = 0 → A a = 0) := by
    filter_upwards [hp, h₁] with a ha he
    obtain ⟨h₀, h₁', h₂', hsign⟩ := (harper_sign ha).2 he
    dsimp only [B, ConePairing.conj]
    rw [inverse_at b h, harper_transport ζ a hs h₀ h₁' h₂']
    exact hsign
  have h₃ : ∀ᵐ a ∂μ, (-B a 0 1).re = 0 := by
    refine ae_re_zero (f := fun a => -B a 0 1) ((hB 0 1).integrable μ).neg
      (h₂.mono fun _ ha => ha.1) ?_
    rw [integral_neg, ht, neg_zero]
  exact hn (h₂.and h₃ |>.mono fun _ ha => ha.1.2 ha.2)

/-- (K4) for nonzero positive densities on the real parameter surface. -/
theorem horizontal_ne_zero (b : Base ζ T η (c0 e s t) (p0 t) (q0 t) N)
    (hs : ‖s‖ = 1) (ht : t = Complex.I * k)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hA : Density A)
    (ca : Covariant T (laurent ζ (c0 e s t) (p0 t) (q0 t)) N μ A)
    (hp : ∀ᵐ a ∂μ, Positive k (A a)) (hn : ¬ A =ᵐ[μ] 0) :
    L μ b hA (horizontal e s t) ≠ 0 := by
  by_cases hk : k = 0
  · subst k
    simp only [Complex.ofReal_zero, mul_zero] at ht
    subst t
    have hs' : s^2 = 1 := by simpa [sub_eq_zero] using h
    exact horizontal_ne_zero_harper b hs' hA ca hp hn
  · exact horizontal_ne_zero_off b hs hk ht h hA hp hn

end CriticalAMO.ConePositive
