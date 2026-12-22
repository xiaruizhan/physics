module

public import AA_FrameRigidity

/-! # The vanishing section and its Wronskian (Frame §3)

The real structure compares the exterior of the unit disk to its interior.
This avoids both a classification of meromorphic functions and a Laurent
expansion at infinity. The input is local coordinate data of a holomorphic
section, not the existence of such a section.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.FrameWronskian
open Filter Set Metric Bornology
open scoped Topology ComplexConjugate

def reflect (z : ℂ) := (conj z)⁻¹

@[simp] theorem norm_reflect (z : ℂ) : ‖reflect z‖ = ‖z‖⁻¹ := by
  simp [reflect]

theorem reflect_ne {z : ℂ} (hz : z ≠ 0) : reflect z ≠ 0 := by
  simp [reflect, hz]

def Hol (f : ℂ → ℂ) : Prop := ∀ z : ℂ, z ≠ 0 → DifferentiableAt ℂ f z

variable {f g W u v a : ℂ → ℂ} {ρ κ : ℂ} {n : ℕ}

/-- A local removable extension and comparison on reflected pairs
suffice for Liouville's theorem. -/
theorem reflected_const (hf : Hol f) (hg : DifferentiableAt ℂ g 0)
    (he : f =ᶠ[𝓝[≠] (0 : ℂ)] g)
    (hr : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖ ≤ ‖f (reflect z)‖) :
    ∀ z : ℂ, z ≠ 0 → f z = g 0 := by
  let F := Function.update f 0 (g 0)
  have hF (z : ℂ) (hz : z ≠ 0) : F z = f z := Function.update_of_ne hz _ _
  have h₀ : F 0 = g 0 := Function.update_self _ _ _
  have hd : Differentiable ℂ F := by
    intro z
    by_cases hz : z = 0
    · subst z
      apply hg.congr_of_eventuallyEq
      filter_upwards [eventually_nhdsWithin_iff.mp he] with x hx
      by_cases hx₀ : x = 0
      · exact hx₀.symm ▸ h₀
      · exact (hF x hx₀).trans (hx hx₀)
    · exact (hf z hz).congr_of_eventuallyEq
        ((continuousAt_id.eventually_ne hz).mono fun x hx => hF x hx)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (((isCompact_closedBall (0 : ℂ) 1).image hd.continuous).isBounded)
  have hb : IsBounded (range F) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨z,rfl⟩
    rcases le_total ‖z‖ 1 with hz | hz
    · exact hC _ ⟨z, by simpa [mem_closedBall], rfl⟩
    have hn : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hz)
    have hm : reflect z ∈ closedBall (0 : ℂ) 1 := by
      simpa [mem_closedBall] using inv_le_one_of_one_le₀ hz
    have hl := hr z hz
    rw [← hF _ hn, ← hF _ (reflect_ne hn)] at hl
    exact hl.trans (hC _ ⟨_, hm, rfl⟩)
  intro z hz
  exact (hF z hz).symm.trans ((hd.apply_eq_apply_of_bounded hb z 0).trans h₀)

/-- Real reflection of the determinant when σv = Tⁿv and the translation
of v has real-structure multiplier (ρT)ⁿ with ‖ρ‖ = 1. -/
def Reflected (W : ℂ → ℂ) (n : ℕ) : Prop :=
  ∀ z, z ≠ 0 → ‖W (reflect z)‖ = ‖z‖^(2*n)*‖W z‖

theorem simple_pole (hn : 1 ≤ n) (hw : Hol W) (hr : Reflected W n)
    (hg : DifferentiableAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * W z = g z)
    (hne : ¬ ∀ z, z ≠ 0 → W z = 0) :
    n = 1 ∧ g 0 ≠ 0 ∧ ∀ z, z ≠ 0 → W z = g 0 / z := by
  have hs (z : ℂ) (hz : z ≠ 0) :
      ‖z‖ * ‖reflect z * W (reflect z)‖ = ‖z‖^(2*n) * ‖W z‖ := by
    rw [norm_mul, norm_reflect, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hz), hr z hz]
  have hF : Hol (fun z => z * W z) :=
    fun z hz => differentiableAt_id.mul (hw z hz)
  have hc : ∀ z, z ≠ 0 → z * W z = g 0 := by
    apply reflected_const hF hg he
    intro z hz
    have hp := zero_lt_one.trans_le hz
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [hs _ (norm_pos_iff.mp hp), norm_mul, ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hz (by omega)) (norm_nonneg _)
  have hg₀ : g 0 ≠ 0 := by
    intro h
    exact hne fun z hz => (mul_eq_zero.mp ((hc z hz).trans h)).resolve_left hz
  refine ⟨?_, hg₀, fun z hz => (eq_div_iff hz).mpr ((mul_comm _ _).trans (hc z hz))⟩
  by_contra hn'
  have hz : (2 : ℂ) ≠ 0 := two_ne_zero
  have hp : 1 < ‖(2 : ℂ)‖ := by norm_num
  have hw₂ : W 2 ≠ 0 := right_ne_zero_of_mul ((hc 2 hz).trans_ne hg₀)
  have hl := hs 2 hz
  rw [hc _ (reflect_ne hz), ← hc 2 hz, norm_mul, ← mul_assoc, ← sq] at hl
  exact (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hp (show 2 < 2*n by omega))
    (norm_pos_iff.mpr hw₂)).ne hl

private theorem no_ratio (ha : Hol a) (han : ∀ z, z ≠ 0 → a z ≠ 0)
    (hr : ∀ z, z ≠ 0 → ‖a (reflect z)‖ = ‖a z‖)
    (hf : DifferentiableAt ℂ f 0) (hg : DifferentiableAt ℂ g 0) (hg₀ : g 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * g z = -z * f z) : False := by
  have hd : DifferentiableAt ℂ (fun z => -z * f z / g z) 0 :=
    (differentiableAt_id.neg.mul hf).div hg hg₀
  have he' : a =ᶠ[𝓝[≠] (0 : ℂ)] fun z => -z * f z / g z := by
    filter_upwards [he, (hg.continuousAt.eventually_ne hg₀).filter_mono
      nhdsWithin_le_nhds] with z hz hn
    exact (eq_div_iff hn).mpr hz
  have hc := reflected_const ha hd he' (fun z hz =>
    (hr z (norm_pos_iff.mp (zero_lt_one.trans_le hz))).symm.le) 1 one_ne_zero
  exact han 1 one_ne_zero (by simpa using hc)

private theorem der_rot (ρ : ℂ) (hf : DifferentiableAt ℂ f 0) :
    DifferentiableAt ℂ (fun z => f (ρ*z)) 0 := by
  have hf' : DifferentiableAt ℂ f (ρ*0) := by simpa
  exact hf'.comp (f := fun z => ρ*z) 0 (by fun_prop)

/-- The two components in the upper chart have translation multipliers
−T and −1/T.  Either nonvanishing coordinate at zero rules out a global
proportionality factor a: use a in the first case, a⁻¹ in the second. -/
theorem no_proportional (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0)
    (h₀ : u 0 ≠ 0 ∨ v 0 ≠ 0) (ha : Hol a) (han : ∀ z, z ≠ 0 → a z ≠ 0)
    (hr : ∀ z, z ≠ 0 → ‖a (reflect z)‖ = ‖a z‖)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * u z = -z * u (ρ*z) ∧
      a z * v z = (-1/z) * v (ρ*z)) : False := by
  rcases h₀ with hu₀ | hv₀
  · exact no_ratio ha han hr (der_rot ρ hu) hu hu₀ (he.mono fun _ h => h.1)
  · refine no_ratio (a := fun z => (a z)⁻¹) (fun z hz => (ha z hz).inv (han z hz))
      (fun z hz => inv_ne_zero (han z hz)) (fun z hz => by simp [hr z hz])
      hv (der_rot ρ hv) (by simpa using hv₀) ?_
    filter_upwards [he, self_mem_nhdsWithin] with z h hz
    have hz₀ : z ≠ 0 := hz
    have h₂ := h.2
    field_simp at h₂
    rw [mul_comm z ρ] at h₂
    apply mul_left_cancel₀ (han z hz₀)
    rw [mul_inv_cancel_left₀ (han z hz₀)]
    linear_combination h₂

/-- P z c denotes that the shifted section is c times the section. At each
nonzero point use any local determinant-one chart in which the first
coordinate of the unshifted section does not vanish at that point. -/
def Charted (P : ℂ → ℂ → Prop) (W : ℂ → ℂ) : Prop :=
  ∀ z, z ≠ 0 → ∃ x y X Y : ℂ → ℂ,
    DifferentiableAt ℂ x z ∧ DifferentiableAt ℂ y z ∧
    DifferentiableAt ℂ X z ∧ DifferentiableAt ℂ Y z ∧
    x z ≠ 0 ∧ (X z ≠ 0 ∨ Y z ≠ 0) ∧
    ∀ᶠ w in 𝓝 z, W w = x w * Y w - y w * X w ∧
      ∀ c, P w c ↔ c * x w = X w ∧ c * y w = Y w

variable {P : ℂ → ℂ → Prop}

theorem Charted.hol (hc : Charted P W) : Hol W := by
  intro z hz
  obtain ⟨x,y,X,Y,hx,hy,hX,hY,-,-,he⟩ := hc z hz
  exact ((hx.mul hY).sub (hy.mul hX)).congr_of_eventuallyEq (he.mono fun _ h => h.1)

/-- Local ratios glue because proportionality is intrinsic. We need not
choose the same nonvanishing coordinate on different charts. -/
theorem Charted.proportional (hc : Charted P W) (hW : ∀ z, z ≠ 0 → W z = 0) :
    ∃ a, Hol a ∧ ∀ z, z ≠ 0 → P z (a z) ∧ a z ≠ 0 := by
  have hp (z : ℂ) : ∃ c : ℂ, z ≠ 0 → P z c ∧ c ≠ 0 := by
    by_cases hz : z = 0
    · exact ⟨0, fun h => (h hz).elim⟩
    obtain ⟨x,y,X,Y,-,-,-,-,hx,hn,he⟩ := hc z hz
    obtain ⟨hw, hP⟩ := he.self_of_nhds
    have h₁ : X z / x z * x z = X z := div_mul_cancel₀ _ hx
    have h₂ : X z / x z * y z = Y z := by
      rw [hW z hz] at hw
      field_simp
      linear_combination hw
    refine ⟨_, fun _ => ⟨(hP _).mpr ⟨h₁,h₂⟩, ?_⟩⟩
    intro h
    rw [h, zero_mul] at h₁ h₂
    exact hn.elim (· h₁.symm) (· h₂.symm)
  choose a ha using hp
  refine ⟨a, ?_, ha⟩
  intro z hz
  obtain ⟨x,y,X,Y,hx,-,hX,-,hxn,-,he⟩ := hc z hz
  apply (hX.div hx hxn).congr_of_eventuallyEq
  filter_upwards [he, hx.continuousAt.eventually_ne hxn,
    continuousAt_id.eventually_ne hz] with w hw hwx hw₀
  exact (eq_div_iff hwx).mpr ((hw.2 _).mp (ha w hw₀).1).1

/-- Upper-end coordinates in a frame whose determinant is the constant κ.
Only the implication from proportionality to the coordinate equations
is used. The local chart here may differ from the charts on ℂ*. -/
def Upper (P : ℂ → ℂ → Prop) (W u v : ℂ → ℂ) (ρ κ : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    W z = κ * (u z * ((-1/z) * v (ρ*z)) - v z * (-z * u (ρ*z))) ∧
    ∀ c, P z c → c * u z = -z * u (ρ*z) ∧ c * v z = (-1/z) * v (ρ*z)

theorem not_zero (hc : Charted P W) (ht : Upper P W u v ρ κ)
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0)
    (h₀ : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (hr : ∀ z c d, z ≠ 0 → P z c → P (reflect z) d → ‖d‖ = ‖c‖) :
    ¬ ∀ z, z ≠ 0 → W z = 0 := by
  intro hW
  obtain ⟨a, ha, hp⟩ := hc.proportional hW
  apply no_proportional (ρ := ρ) hu hv h₀ ha (fun z hz => (hp z hz).2)
    (fun z hz => hr _ _ _ hz (hp z hz).1 (hp _ (reflect_ne hz)).1)
  filter_upwards [ht, self_mem_nhdsWithin] with z hz hn
  exact hz.2 _ (hp z hn).1

/-- The divisor forces exactly one zero at infinity.  In fact the
coefficient of the simple pole is read off from the two upper coordinates. -/
theorem wronskian (hn : 1 ≤ n) (hc : Charted P W) (ht : Upper P W u v ρ κ)
    (hu : DifferentiableAt ℂ u 0) (hv : DifferentiableAt ℂ v 0)
    (h₀ : u 0 ≠ 0 ∨ v 0 ≠ 0)
    (hr : ∀ z c d, z ≠ 0 → P z c → P (reflect z) d → ‖d‖ = ‖c‖)
    (hw : Reflected W n) :
    n = 1 ∧ -κ*u 0*v 0 ≠ 0 ∧ ∀ z, z ≠ 0 → W z = -κ*u 0*v 0 / z := by
  let g := fun z => κ * (z*z * v z * u (ρ*z) - u z * v (ρ*z))
  have hg : DifferentiableAt ℂ g 0 :=
    ((((differentiableAt_id.mul differentiableAt_id).mul hv).mul (der_rot ρ hu)).sub
      (hu.mul (der_rot ρ hv))).const_mul κ
  have he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z * W z = g z := by
    filter_upwards [ht, self_mem_nhdsWithin] with z hz hn
    have hz₀ : z ≠ 0 := hn
    rw [hz.1]
    unfold g
    field_simp
    ring
  have h := simple_pole hn hc.hol hw hg he (not_zero hc ht hu hv h₀ hr)
  rwa [show g 0 = -κ*u 0*v 0 by simp [g, mul_assoc]] at h

theorem reflected_of_real {d : ℂ} (hd : ‖d‖ = 1) (hρ : ‖ρ‖ = 1)
    (h : ∀ z, z ≠ 0 → d * conj (W (reflect z)) = z^n * (ρ*z)^n * W z) :
    Reflected W n := by
  intro z hz
  simpa [norm_mul, norm_pow, hd, hρ, two_mul, pow_add] using congrArg norm (h z hz)

end CriticalAMO.FrameWronskian
