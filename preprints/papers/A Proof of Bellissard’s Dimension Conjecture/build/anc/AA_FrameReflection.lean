module

public import AA_FrameSection
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Real normalization of a homogeneous section (Frame §3)

The determinant transition data identify the wedge of two sections
with a scalar holomorphic function.  Reflection is used after division
by the exact power at infinity, so that the quotient is again a
holomorphic section which vanishes at infinity.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.FrameSection
open Filter Set Matrix Metric Bornology
open Tangent (Mat)
open FrameWronskian (reflect reflect_ne)
open scoped Topology ComplexConjugate

/-- The local frames have determinant one relative to the same volume
form. Its coefficient in the global smooth frame is δ, not necessarily
one until the end frame is reached. -/
structure Volume (A : Atlas) where
  δ : ℂ → ℂ
  change : ∀ z, ∀ᶠ w in 𝓝 z, (A.B z w).det = δ w
  far : ∀ᶠ w in cobounded ℂ, δ w = 1

variable {A : Atlas} {u v : ℂ → Vec} {n : ℕ}

def wedge (x y : Vec) := x 0*y 1 - x 1*y 0

theorem wedge_mul (B : Mat) (x y : Vec) :
    wedge (B *ᵥ x) (B *ᵥ y) = B.det * wedge x y := by
  simp [wedge, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

theorem OrderAtInfinity.vanishes (hi : OrderAtInfinity v n) (hn : 1 ≤ n) :
    Vanishes v := by
  obtain ⟨g,hg,-,he⟩ := hi
  exact ⟨fun z => z^n • g z, (analyticAt_id.pow n).smul hg,
    by simp [zero_pow (show n ≠ 0 by omega)], he⟩

theorem Vanishes.tendsto (hi : Vanishes v) :
    Tendsto v (cobounded ℂ) (𝓝 0) := by
  obtain ⟨g,hg,hg₀,he⟩ := hi
  rw [← hg₀]
  apply (hg.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
  filter_upwards [tendsto_inv₀_cobounded'.eventually he] with z hz
  simpa using hz.symm

theorem Regular.wedge_zero (V : Volume A) (hu : Regular A u) (hv : Regular A v)
    (hu₀ : Vanishes u) (hv₀ : Vanishes v) (z : ℂ) : wedge (u z) (v z) = 0 := by
  let f := fun w => V.δ w * wedge (u w) (v w)
  have hf : Differentiable ℂ f := by
    intro p
    have hx := differentiableAt_pi.mp (hu p).differentiableAt
    have hy := differentiableAt_pi.mp (hv p).differentiableAt
    apply (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).congr_of_eventuallyEq
    filter_upwards [V.change p] with w hw
    change V.δ w * wedge (u w) (v w) = wedge (A.B p w *ᵥ u w) (A.B p w *ᵥ v w)
    rw [wedge_mul, hw]
  have hz : f z = 0 := by
    apply hf.apply_eq_of_tendsto_cocompact
    rw [← cobounded_eq_cocompact]
    have hw : ContinuousAt (fun p : Vec × Vec => wedge p.1 p.2) (0,0) := by
      unfold wedge
      fun_prop
    have ht := hw.tendsto.comp (hu₀.tendsto.prodMk_nhds hv₀.tendsto)
    rw [show wedge 0 0 = 0 by simp [wedge]] at ht
    apply ht.congr'
    filter_upwards [V.far] with x hx
    simp [f, hx]
  have hd : V.δ z ≠ 0 := (V.change z).self_of_nhds.symm.trans_ne (A.invert z).self_of_nhds
  exact (mul_eq_zero.mp hz).resolve_left hd

private theorem nonzero_index {x : Vec} (hx : x ≠ 0) : ∃ i, x i ≠ 0 := by
  by_contra! h
  exact hx (funext h)

private theorem dependent {x y : Vec} (hx : x ≠ 0) (hw : wedge x y = 0) :
    ∃ c : ℂ, y = c • x := by
  unfold wedge at hw
  by_cases h : x 0 = 0
  · have h' : x 1 ≠ 0 := by
      intro h'
      exact hx (by ext i; fin_cases i <;> simp [h,h'])
    refine ⟨y 1 / x 1, ?_⟩
    have hy : y 0 = 0 := (mul_eq_zero.mp (by simpa [h] using hw : x 1 * y 0 = 0)).resolve_left h'
    ext i
    fin_cases i <;> simp [h, hy, div_mul_cancel₀ _ h']
  · refine ⟨y 0 / x 0, ?_⟩
    ext i
    fin_cases i <;> simp [div_mul_cancel₀ _ h]
    field_simp
    linear_combination hw

private theorem ratio {f g : ℂ → Vec} {z c : ℂ} {i : Fin 2}
    (hn : f z i ≠ 0) (he : g z = c • f z) : c = g z i / f z i := by
  rw [he, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hn]

/-- Two normalized homogeneous sections with the same vanishing order
at infinity are related by a constant as soon as the first has no finite
zeros. The scalar is computed in any nonvanishing local coordinate. -/
theorem Regular.rigid (V : Volume A) (hu : Regular A u) (hv : Regular A v)
    (hu₀ : ∀ z, u z ≠ 0) (hn : 1 ≤ n)
    (hui : OrderAtInfinity u n) (hvi : OrderAtInfinity v n) :
    ∃ c : ℂ, ∀ z, v z = c • u z := by
  have hw := hu.wedge_zero V hv (hui.vanishes hn) (hvi.vanishes hn)
  choose a ha using fun z => dependent (hu₀ z) (hw z)
  have hd : Differentiable ℂ a := by
    intro z
    let f := fun w => A.B z w *ᵥ u w
    let g := fun w => A.B z w *ᵥ v w
    have hf : f z ≠ 0 := fun h => hu₀ z (mulVec_injective_of_det_ne_zero
      (A.invert z).self_of_nhds (h.trans (mulVec_zero _).symm))
    obtain ⟨i,hi⟩ := nonzero_index hf
    have hx := differentiableAt_pi.mp (hu z).differentiableAt i
    have hy := differentiableAt_pi.mp (hv z).differentiableAt i
    apply (hy.div hx hi).congr_of_eventuallyEq
    filter_upwards [hx.continuousAt.eventually_ne hi] with w hw'
    exact ratio (f := f) (g := g) (i := i) hw' (by simp only [g, f, ha w, mulVec_smul])
  obtain ⟨f,hf,hf₀,he⟩ := hui
  obtain ⟨g,hg,-,he'⟩ := hvi
  obtain ⟨i,hi⟩ := nonzero_index hf₀
  have hx := differentiableAt_pi.mp hf.differentiableAt i
  have hy := differentiableAt_pi.mp hg.differentiableAt i
  have hlim : Tendsto a (cocompact ℂ) (𝓝 (g 0 i / f 0 i)) := by
    rw [← cobounded_eq_cocompact]
    apply ((hy.div hx hi).continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr'
    have h₁ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), a w⁻¹ = g w i / f w i := by
      filter_upwards [he, he', (hx.continuousAt.eventually_ne hi).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw' hwi hw₀
      apply ratio (f := f) (g := g) (i := i) hwi
      apply smul_right_injective _ (pow_ne_zero n (show w ≠ 0 from hw₀))
      dsimp only
      rw [← hw', ha, hw, smul_comm]
    filter_upwards [tendsto_inv₀_cobounded'.eventually h₁] with z hz
    simpa using hz.symm
  exact ⟨_, fun z => by rw [ha, hd.apply_eq_of_tendsto_cocompact z hlim]⟩

def MatrixGerm (M : ℂ → Mat) (z : ℂ) : Prop :=
  ∀ i j, AnalyticAt ℂ (fun w => M w i j) z

theorem MatrixGerm.mulVec {M : ℂ → Mat} {z : ℂ}
    (hM : MatrixGerm M z) (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun w => M w *ᵥ u w) z := by
  have h : ∀ᶠ w in 𝓝 z, ∀ i j, DifferentiableAt ℂ (fun p => M p i j) w :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Complex.analyticAt_iff_eventually_differentiableAt.mp (hM i j)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [h, hu.eventually_analyticAt] with w hw hv
  refine differentiableAt_pi.mpr fun i => ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hd := differentiableAt_pi.mp hv.differentiableAt
  exact ((hw i 0).mul (hd 0)).add ((hw i 1).mul (hd 1))

private theorem mirror {z : ℂ} (hu : AnalyticAt ℂ u (conj z)) :
    AnalyticAt ℂ (fun w => star (u (conj w))) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(Complex.continuous_conj.tendsto z).eventually hu.eventually_analyticAt]
    with w hw
  exact differentiableAt_star_conj_iff.mpr hw.differentiableAt

/-- J is the conjugate-linear real involution in the smooth frame. The
three chart identities describe its local holomorphic transitions,
including the two end charts, where the frame near infinity is fixed.
No action on global holomorphic sections is postulated. -/
structure Reality (A : Atlas) where
  J : ℂ → Vec → Vec
  anti : ∀ z, z ≠ 0 → ∀ (c : ℂ) x, J z (c • x) = conj c • J z x
  invol : ∀ z, z ≠ 0 → ∀ x, J z (J (reflect z) x) = x
  local_change : ∀ z, z ≠ 0 → ∃ H, MatrixGerm H z ∧
    ∀ᶠ w in 𝓝 z, ∀ x, A.B z w *ᵥ J w x =
      H w *ᵥ star (A.B (reflect z) (reflect w) *ᵥ x)
  to_zero : ∃ H, MatrixGerm H 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ x, A.B 0 w *ᵥ J w x = H w *ᵥ star x
  to_infty : ∃ K, MatrixGerm K 0 ∧ (K 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ x,
      J w⁻¹ x = K w *ᵥ star (A.B 0 (conj w) *ᵥ x)

namespace Reality

variable (R : Reality A)

def twist (R : Reality A) (n : ℕ) (u : ℂ → Vec) (z : ℂ) : Vec :=
  (z^n)⁻¹ • R.J z (u (reflect z))

theorem analytic_twist (hu : Regular A u) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    AnalyticAt ℂ (fun w => A.B z w *ᵥ R.twist n u w) z := by
  obtain ⟨H,hH,he⟩ := R.local_change z hz
  let f := fun w => A.B (reflect z) w *ᵥ u w
  have hf : AnalyticAt ℂ f (conj z⁻¹) := by
    rw [map_inv₀]
    exact hu (reflect z)
  have hg : AnalyticAt ℂ (fun w => star (f (reflect w))) z := by
    simpa [Function.comp_def, reflect] using
      (mirror hf).comp_of_eq (analyticAt_id.inv hz) rfl
  have hs : AnalyticAt ℂ (fun w => (w^n)⁻¹) z :=
    (analyticAt_id.pow n).inv (pow_ne_zero n hz)
  apply (hs.smul (hH.mulVec hg)).congr
  filter_upwards [he] with w hw
  rw [twist, mulVec_smul, hw]
  rfl

private theorem conj_tendsto :
    Tendsto (conj : ℂ → ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, ?_⟩
  · simpa using (Complex.continuous_conj.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    simpa using hz

/-- The power removed at the upper end is exactly the vanishing order
of the original section at infinity. -/
theorem extend (hu : Regular A u) (hui : OrderAtInfinity u n) :
    ∃ v, Regular A v ∧ ∀ z, z ≠ 0 → v z = R.twist n u z := by
  obtain ⟨H,hH,he⟩ := R.to_zero
  obtain ⟨g,hg,-,hg'⟩ := hui
  let f := fun w => H w *ᵥ star (g (conj w))
  have hf : AnalyticAt ℂ f 0 := hH.mulVec (mirror (by simpa using hg))
  let v := Function.update (R.twist n u) 0 ((A.B 0 0)⁻¹ *ᵥ f 0)
  have h₀ : A.B 0 0 *ᵥ v 0 = f 0 := by
    rw [show v 0 = _ from Function.update_self _ _ _, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.invert 0).self_of_nhds), one_mulVec]
  have hv (z) (hz : z ≠ 0) : v z = R.twist n u z := Function.update_of_ne hz _ _
  refine ⟨v, ?_, hv⟩
  intro z
  by_cases hz : z = 0
  · subst z
    apply hf.congr
    filter_upwards [eventually_nhdsWithin_iff.mp (he.and (conj_tendsto.eventually hg'))]
      with w hw
    by_cases hw₀ : w = 0
    · subst w
      exact h₀.symm
    obtain ⟨hJ,hg''⟩ := hw hw₀
    rw [hv _ hw₀, twist, reflect, hg'', mulVec_smul, hJ, star_smul, mulVec_smul]
    simp [f, inv_smul_smul₀ (pow_ne_zero n hw₀)]
  · apply (R.analytic_twist hu hz n).congr
    filter_upwards [continuousAt_id.eventually_ne hz] with w hw
    rw [hv w hw]

theorem order (hu : Regular A u) (h₀ : u 0 ≠ 0)
    (hv : ∀ z, z ≠ 0 → v z = R.twist n u z) :
    OrderAtInfinity v n := by
  obtain ⟨K,hK,hK₀,he⟩ := R.to_infty
  let g := fun w => A.B 0 w *ᵥ u w
  have hg : AnalyticAt ℂ g 0 := hu 0
  have hg₀ : g 0 ≠ 0 := fun h => h₀ (mulVec_injective_of_det_ne_zero
    (A.invert 0).self_of_nhds (h.trans (mulVec_zero _).symm))
  refine ⟨fun w => K w *ᵥ star (g (conj w)), hK.mulVec (mirror (by simpa using hg)),
    ?_, ?_⟩
  · intro h
    have h' := mulVec_injective_of_det_ne_zero hK₀ (h.trans (mulVec_zero _).symm)
    simp [hg₀] at h'
  · filter_upwards [he, self_mem_nhdsWithin] with w hw hw₀
    rw [hv w⁻¹ (inv_ne_zero hw₀), twist]
    simp [reflect, hw, g]

/-- It suffices to apply the real involution twice over T = 1. -/
private theorem unit_of_invol {c : ℂ} {x : Vec} (hx : x ≠ 0)
    (he : R.J 1 x = c • x) : ‖c‖ = 1 := by
  have hh := R.invol 1 one_ne_zero x
  rw [show reflect 1 = 1 by simp [reflect], he, R.anti 1 one_ne_zero, he, smul_smul] at hh
  have hc : conj c * c = 1 := by
    apply smul_left_injective ℂ hx
    exact hh.trans (one_smul _ _).symm
  have hn := congrArg norm hc
  rw [norm_mul, Complex.norm_conj, norm_one] at hn
  nlinarith [norm_nonneg c]

private theorem unit_phase {c : ℂ} (hc : ‖c‖ = 1) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ conj d * c = d := by
  by_cases h : c = -1
  · exact ⟨Complex.I, by simp, by simp [h]⟩
  have hn : 1+c ≠ 0 := by
    intro he
    exact h (eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he))
  have hh : conj (1+c) * c = 1+c := by
    rw [map_add, map_one, add_mul, one_mul, mul_comm (conj c),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp [add_comm]
  refine ⟨(1+c)/‖1+c‖, ?_, ?_⟩
  · simp [norm_ne_zero_iff.mpr hn]
  · rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, hh]

/-- After a constant unit rescaling the section has exactly
σu = Tⁿu on the punctured plane. -/
theorem normalize_phase (V : Volume A) (hu : Regular A u) (hu₀ : ∀ z, u z ≠ 0)
    (hn : 1 ≤ n) (hui : OrderAtInfinity u n) :
    ∃ d : ℂ, ‖d‖ = 1 ∧ ∀ z, z ≠ 0 →
      R.J z (d • u (reflect z)) = z^n • (d • u z) := by
  obtain ⟨v,hv,ht⟩ := R.extend hu hui
  obtain ⟨c,hc⟩ := hu.rigid V hv hu₀ hn hui (R.order hu (hu₀ 0) ht)
  have hJ (z : ℂ) (hz : z ≠ 0) : R.J z (u (reflect z)) = z^n • (c • u z) := by
    rw [← hc, ht z hz, twist, smul_inv_smul₀ (pow_ne_zero n hz)]
  have h₁ : ‖c‖ = 1 :=
    R.unit_of_invol (hu₀ 1) (by simpa [reflect] using hJ 1 one_ne_zero)
  obtain ⟨d,hd,hdc⟩ := unit_phase h₁
  refine ⟨d,hd,fun z hz => ?_⟩
  rw [R.anti _ hz, hJ _ hz, smul_comm (conj d) (z^n), smul_smul (conj d), hdc]

/-- Starting with a nonzero homogeneous solution, remove its exact
finite divisor and fix its phase. This is the section to which the
Wronskian argument applies. -/
theorem normalized_section (V : Volume A) (hv : Regular A v)
    (hne : ∃ z, v z ≠ 0) (hi : Vanishes v) :
    ∃ (p : Polynomial ℂ) (d : ℂ) (u : ℂ → Vec) (n : ℕ),
      p.Monic ∧ ‖d‖ = 1 ∧ (∀ z, d • v z = p.eval z • u z) ∧
      Regular A u ∧ (∀ z, u z ≠ 0) ∧ 1 ≤ n ∧ OrderAtInfinity u n ∧
      ∀ z, z ≠ 0 → R.J z (u (reflect z)) = z^n • u z := by
  obtain ⟨p,u,n,hp,he,hu,hu₀,hn,hui⟩ := hv.normalize hne hi
  obtain ⟨d,hd,hJ⟩ := R.normalize_phase V hu hu₀ hn hui
  have hd₀ : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  have hd' (z : ℂ) : AnalyticAt ℂ (fun _ : ℂ => d) z := analyticAt_const
  refine ⟨p,d,fun z => d • u z,n,hp,hd,?_,?_,
    fun z => smul_ne_zero hd₀ (hu₀ z),hn,?_,hJ⟩
  · intro z
    rw [he, smul_comm]
  · intro z
    simp only [mulVec_smul]
    exact (hd' z).smul (hu z)
  · obtain ⟨g,hg,hg₀,hg'⟩ := hui
    refine ⟨fun w => d • g w, (hd' 0).smul hg, smul_ne_zero hd₀ hg₀, ?_⟩
    filter_upwards [hg'] with w hw
    rw [hw, smul_comm]

end Reality

end CriticalAMO.FrameSection
