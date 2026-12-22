module

public import AA_GreenGap
public import AA_TwistCenter
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

/-! # A uniform Green-column bound for the finite twisted Harper operator -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Harper
open Complex (I)
open scoped Real ComplexConjugate InnerProductSpace

variable {q : ℕ} [NeZero q] {r θ E ε : ℝ}

private theorem V_exp (r θ : ℝ) (i : ℤ) :
    let w := (root r)^i * (Circle.exp (2*π*θ):ℂ)
    V r θ i = w + w⁻¹ := by
  dsimp only
  have hw : (root r)^i * (Circle.exp (2*π*θ):ℂ) =
      (Circle.exp (2*π*(i*r+θ)):ℂ) := by
    rw [show 2*π*(i*r+θ) = i*(2*π*r)+2*π*θ by ring, Circle.exp_add,
      Circle.exp_intCast_mul]
    simp [root]
  rw [hw, V, Circle.coe_exp, Complex.ofReal_mul 2 (Real.cos _), Complex.ofReal_ofNat,
    Complex.ofReal_cos, Complex.cos, neg_mul, Complex.exp_neg]
  ring

theorem V_zmod (hη : IsPrimitiveRoot (root r) q) (θ : ℝ) (i : ℤ) :
    V r θ (i:ZMod q).val = V r θ i := by
  rw [ZMod.val_intCast, V_exp, V_exp]
  have he : (root r)^i = (root r)^(i%(q:ℤ)) := by
    have hn := hη.ne_zero (NeZero.ne _)
    calc
      _ = (root r)^(i%(q:ℤ)+(q:ℤ)*(i/(q:ℤ))) := by rw [Int.emod_add_mul_ediv]
      _ = _ := by
        rw [zpow_add₀ hn, zpow_mul, zpow_natCast, hη.pow_eq_one, one_zpow, mul_one]
  rw [he]

abbrev TwistSpace (q : ℕ) := EuclideanSpace ℂ (ZMod q)

def twistH (q : ℕ) [NeZero q] (r θ : ℝ) : TwistSpace q →L[ℂ] TwistSpace q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (fun i : ZMod q =>
        (centerPhase q:ℂ) * v (i+1) + (centerPhase q:ℂ)⁻¹ * v (i-1) + V r θ i.val * v i)
      map_add' := by
        intro x y
        ext i
        simp
        ring
      map_smul' := by
        intro c x
        ext i
        simp
        ring }

theorem twistH_apply (r θ : ℝ) (v : TwistSpace q) (i : ZMod q) :
    twistH q r θ v i = (centerPhase q:ℂ) * v (i+1) +
      (centerPhase q:ℂ)⁻¹ * v (i-1) + V r θ i.val * v i := rfl

private theorem conj_phase (q : ℕ) : conj (centerPhase q:ℂ) = (centerPhase q:ℂ)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_right
  simp [Complex.mul_conj']

theorem twistH_self (r θ : ℝ) : IsSelfAdjoint (twistH q r θ) := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪twistH q r θ x, y⟫_ℂ = ⟪x, twistH q r θ y⟫_ℂ
  let c := (centerPhase q:ℂ)
  have h₁ : (∑ i : ZMod q, y i * (c⁻¹ * conj (x (i+1)))) =
      ∑ i : ZMod q, c⁻¹ * y (i-1) * conj (x i) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1:ZMod q))
      (fun i => c⁻¹ * y (i-1) * conj (x i))]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring
  have h₂ : (∑ i : ZMod q, y i * (c * conj (x (i-1)))) =
      ∑ i : ZMod q, c * y (i+1) * conj (x i) := by
    rw [← Equiv.sum_comp (Equiv.addRight (-1:ZMod q))
      (fun i => c * y (i+1) * conj (x i))]
    apply Finset.sum_congr rfl
    intro i _
    simp [sub_eq_add_neg]
    ring
  have hr (i : ZMod q) : conj (V r θ i.val) = V r θ i.val := Complex.conj_ofReal _
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, twistH_apply, map_add, map_mul, map_inv₀, conj_phase,
    inv_inv, hr, mul_add, add_mul, Finset.sum_add_distrib]
  rw [h₁, h₂, add_comm (∑ i : ZMod q, c⁻¹ * y (i-1) * conj (x i))]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem twistH_int (hη : IsPrimitiveRoot (root r) q) (θ : ℝ) (v : TwistSpace q) (i : ℤ) :
    twistH q r θ v (i : ZMod q) = (centerPhase q:ℂ) * v ((i:ZMod q)+1) +
      (centerPhase q:ℂ)⁻¹ * v ((i:ZMod q)-1) + V r θ i * v (i:ZMod q) := by
  rw [twistH_apply, V_zmod hη]

theorem twistH_eigen_center (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hθ : (Circle.exp (2*π*θ):ℂ)^q = I)
    {v : TwistSpace q} (hn : v ≠ 0) (hv : twistH q r θ v = (E:ℂ) • v) :
    center (root r) q E 1 0 = 0 := by
  let f := fun i : ℤ => v (i : ZMod q)
  have hp (i : ℤ) : f (i+q) = f i := by simp [f]
  have hne : ∃ j, f j ≠ 0 := by
    by_contra! h
    apply hn
    ext i
    simpa [f] using h i.val
  refine center_of_twist hq hη hθ (centerPhase_pow hq) hp hne ?_
  intro i
  have h := congrArg (fun w : TwistSpace q => w (i : ZMod q)) hv
  simpa only [f, Int.cast_add, Int.cast_sub, Int.cast_one, twistH_int hη, PiLp.smul_apply,
    smul_eq_mul] using h

def twistDiff (q : ℕ) [NeZero q] (r θ E : ℝ) : TwistSpace q →L[ℂ] TwistSpace q :=
  (E:ℂ) • (1 : TwistSpace q →L[ℂ] TwistSpace q) - twistH q r θ

theorem twistDiff_self (r θ E : ℝ) : IsSelfAdjoint (twistDiff q r θ E) := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (twistH_self (q := q) r θ)
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change ⟪(E:ℂ) • x - twistH q r θ x, y⟫_ℂ = ⟪x, (E:ℂ) • y - twistH q r θ y⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  exact congrArg (fun z => (E:ℂ) * ⟪x,y⟫_ℂ - z) (h x y)

theorem twist_green (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hθ : (Circle.exp (2*π*θ):ℂ)^q = I) (hε : 0 < ε)
    (hg : ∀ e : ℝ, center (root r) q e 1 0 = 0 → ε ≤ |E-e|) :
    ∃ v : EuclideanSpace ℂ (ZMod q), ‖v‖ ≤ ε⁻¹ ∧ ∀ i : ℤ, (E:ℂ)*v (i:ZMod q) -
      ((centerPhase q:ℂ) * v ((i:ZMod q)+1) + (centerPhase q:ℂ)⁻¹*v ((i:ZMod q)-1) +
        V r θ i * v (i:ZMod q)) = if (i:ZMod q) = 0 then 1 else 0 := by
  have hgap (d : ℝ) (hd : ∃ v : TwistSpace q, v ≠ 0 ∧ twistDiff q r θ E v = (d:ℂ) • v) :
      ε ≤ |d| := by
    obtain ⟨v, hn, hv⟩ := hd
    have he : twistH q r θ v = ((E-d:ℝ):ℂ) • v := by
      change (E:ℂ) • v - twistH q r θ v = (d:ℂ) • v at hv
      rw [Complex.ofReal_sub, sub_smul]
      rw [← hv, sub_sub_cancel]
    simpa using hg (E-d) (twistH_eigen_center hq hη hθ hn he)
  let δ : TwistSpace q := PiLp.single 2 0 (1:ℂ)
  obtain ⟨v,hv,hn⟩ := green_gap (twistDiff_self r θ E) hε hgap δ
  refine ⟨v, by simpa [δ, PiLp.norm_single] using hn, fun i => ?_⟩
  have h := congrArg (fun w : TwistSpace q => w (i:ZMod q)) hv
  change (E:ℂ)*v (i:ZMod q) - twistH q r θ v (i:ZMod q) = δ (i:ZMod q) at h
  rwa [twistH_int hη, show δ (i:ZMod q) = _ from PiLp.single_apply 2 ℂ 0 1 (i:ZMod q)] at h

end CriticalAMO.Chambers
