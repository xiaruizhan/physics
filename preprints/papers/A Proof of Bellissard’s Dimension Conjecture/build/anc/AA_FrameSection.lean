module

public import AA_FrameWronskian
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-! # Removing the finite divisor of a vanishing section (Frame §3)

Coordinates are relative to a global smooth frame on ℂ.  Only the product
of a local change-of-frame matrix with the section must be holomorphic.
At infinity the smooth frame already agrees with the end frame.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.FrameSection
open Filter Set Matrix Metric Bornology
open Tangent (Mat)
open scoped Topology ComplexConjugate

abbrev Vec := Fin 2 → ℂ

/-- Germs of changes from the smooth frame to local holomorphic frames.
No compatibility beyond invertibility is required for removing zeros. -/
structure Atlas where
  B : ℂ → ℂ → Mat
  invert : ∀ z, ∀ᶠ w in 𝓝 z, (B z w).det ≠ 0

def Regular (A : Atlas) (v : ℂ → Vec) : Prop :=
  ∀ z, AnalyticAt ℂ (fun w => A.B z w *ᵥ v w) z

def Vanishes (v : ℂ → Vec) : Prop :=
  ∃ g : ℂ → Vec, AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w⁻¹ = g w

def OrderAtInfinity (v : ℂ → Vec) (n : ℕ) : Prop :=
  ∃ g : ℂ → Vec, AnalyticAt ℂ g 0 ∧ g 0 ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w⁻¹ = w^n • g w

variable {A : Atlas} {v u : ℂ → Vec} {a : ℂ} {n : ℕ}

private theorem zero_chart (z : ℂ)
    (h : ∀ᶠ w in 𝓝 z, A.B z w *ᵥ v w = 0) :
    ∀ᶠ w in 𝓝 z, v w = 0 := by
  filter_upwards [A.invert z, h] with w hn hw
  exact mulVec_injective_of_det_ne_zero hn (hw.trans (mulVec_zero _).symm)

/-- Unique continuation in the absence of a global holomorphic frame. -/
theorem Regular.nontrivial_germ (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (a : ℂ) :
    ¬ ∀ᶠ w in 𝓝 a, v w = 0 := by
  let S := {z | ∀ᶠ w in 𝓝 z, v w = 0}
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun _ hz =>
    Eventually.eventually_nhds hz
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
    have hi := (hv z).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun h => hz (zero_chart z h))
    filter_upwards [eventually_nhdsWithin_iff.mp hi] with w hw
    by_cases hwz : w = z
    · exact hwz.symm ▸ hz
    · intro h
      have he := (show ∀ᶠ x in 𝓝 w, v x = 0 from h).self_of_nhds
      exact hw hwz (by rw [he, mulVec_zero])
  intro ha
  have hS : S = univ := (isClopen_iff.mp ⟨hc,ho⟩).resolve_left
    (fun he => (show a ∈ S from ha) |> fun h => by simp [he] at h)
  obtain ⟨z,hz⟩ := hn
  have hh : ∀ᶠ x in 𝓝 z, v x = 0 := show z ∈ S by rw [hS]; trivial
  exact hz hh.self_of_nhds

theorem Regular.isolated (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (a : ℂ) :
    ∀ᶠ w in 𝓝[≠] a, v w ≠ 0 := by
  have hi := (hv a).eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => hv.nontrivial_germ hn a (zero_chart a h))
  exact hi.mono fun w hw he => hw (by rw [he, mulVec_zero])

theorem Regular.order (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (hi : Vanishes v) :
    ∃ n, 1 ≤ n ∧ OrderAtInfinity v n := by
  obtain ⟨g,hg,hg₀,he⟩ := hi
  have hng : ¬ ∀ᶠ w in 𝓝 (0 : ℂ), g w = 0 := by
    intro h
    have h₁ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w⁻¹ = 0 := by
      filter_upwards [he, h.filter_mono nhdsWithin_le_nhds] with w hw hw'
      exact hw.trans hw'
    obtain ⟨w, hw, hw₀⟩ := ((eventually_eventually_nhdsWithin.mpr h₁).and
      (show ∀ᶠ w in 𝓝[≠] (0 : ℂ), w ≠ 0 from self_mem_nhdsWithin)).exists
    rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hw₀)] at hw
    have ht : Tendsto (Inv.inv : ℂ → ℂ) (𝓝 w⁻¹) (𝓝 w) := by
      simpa using (continuousAt_inv₀ (inv_ne_zero hw₀)).tendsto
    apply hv.nontrivial_germ hn w⁻¹
    simpa using ht.eventually hw
  obtain ⟨n,f,hf,hf₀,hg'⟩ := hg.exists_eventuallyEq_pow_smul_ne_zero_iff.mpr hng
  refine ⟨n, ?_, f, hf, hf₀, ?_⟩
  · have hh := hg'.self_of_nhds
    by_contra! h
    simp [hg₀, show n = 0 by omega, hf₀.symm] at hh
  · filter_upwards [he, hg'.filter_mono nhdsWithin_le_nhds] with w hw hw'
    simpa using hw.trans hw'

theorem Regular.finite_zeros (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (hi : Vanishes v) :
    {z | v z = 0}.Finite := by
  obtain ⟨n,-,g,hg,hg₀,he⟩ := hv.order hn hi
  have hb : IsBounded {z | v z = 0} := by
    have h₁ : ∀ᶠ w in 𝓝[≠] (0 : ℂ), v w⁻¹ ≠ 0 := by
      filter_upwards [he, (hg.continuousAt.eventually_ne hg₀).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hg' hw₀
      rw [hw]
      exact smul_ne_zero (pow_ne_zero n hw₀) hg'
    rw [isBounded_def]
    filter_upwards [tendsto_inv₀_cobounded'.eventually h₁] with z hz
    simpa using hz
  obtain ⟨hc, hd⟩ := (isClosed_and_discrete_iff (S := {z | v z = 0})).mpr
    fun z => disjoint_principal_right.mpr (hv.isolated hn z)
  exact (isCompact_of_isClosed_isBounded hc hb).finite hd

/-- Divide by a finite factor in the infinity chart. Its reciprocal in
the coordinate w = 1/z is w/(1−aw), holomorphic even at w = 0. -/
theorem Vanishes.divide (hi : Vanishes v) (he : ∀ z, v z = (z-a)^n • u z) :
    Vanishes u := by
  obtain ⟨g, hg, hg₀, h⟩ := hi
  have hd : AnalyticAt ℂ (fun w => w/(1-a*w)) 0 :=
    analyticAt_id.div (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (by simp)
  refine ⟨fun w => (w/(1-a*w))^n • g w, (hd.pow _).smul hg, by simp [hg₀], ?_⟩
  have hn : ∀ᶠ w in 𝓝 (0 : ℂ), 1-a*w ≠ 0 :=
    (show ContinuousAt (fun w => 1-a*w) (0 : ℂ) by fun_prop).eventually_ne (by simp)
  filter_upwards [h, hn.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with w hw hx hw₀
  have hw' : w ≠ 0 := hw₀
  have hm : w/(1-a*w)*(w⁻¹-a) = 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hx, mul_sub, mul_inv_cancel₀ hw', one_mul, mul_comm w a]
  rw [← hw, he, smul_smul, ← mul_pow, hm, one_pow, one_smul]

/-- Remove the full local multiplicity in a single step. The value at
the zero is fixed by the local holomorphic coordinates, not by a choice
of limit in a nonholomorphic global trivialization. -/
theorem Regular.remove (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (ha : v a = 0) :
    ∃ (n : ℕ) (u : ℂ → Vec), 1 ≤ n ∧ Regular A u ∧ u a ≠ 0 ∧
      ∀ z, v z = (z-a)^n • u z := by
  obtain ⟨n,g,hg,hg₀,he⟩ := (hv a).exists_eventuallyEq_pow_smul_ne_zero_iff.mpr
    (fun h => hv.nontrivial_germ hn a (zero_chart a h))
  have hn' : 1 ≤ n := by
    by_contra! h
    have hh := he.self_of_nhds
    simp [ha, show n = 0 by omega, hg₀.symm] at hh
  let u := Function.update (fun z => ((z-a)^n)⁻¹ • v z) a ((A.B a a)⁻¹ *ᵥ g a)
  have hu (z) (hz : z ≠ a) : u z = ((z-a)^n)⁻¹ • v z := Function.update_of_ne hz _ _
  have hu₀ : A.B a a *ᵥ u a = g a := by
    rw [show u a = _ from Function.update_self _ _ _, mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.invert a).self_of_nhds), one_mulVec]
  refine ⟨n, u, hn', ?_, fun h => hg₀ (hu₀.symm.trans (by rw [h, mulVec_zero])), ?_⟩
  · intro p
    by_cases hp : p = a
    · subst p
      apply hg.congr
      filter_upwards [he] with w hw
      by_cases hw₀ : w = a
      · subst w
        exact hu₀.symm
      · rw [hu _ hw₀, mulVec_smul, hw, inv_smul_smul₀ (pow_ne_zero n (sub_ne_zero.mpr hw₀))]
    · have hd : AnalyticAt ℂ (fun w => ((w-a)^n)⁻¹) p :=
        ((analyticAt_id.sub analyticAt_const).pow _).inv (pow_ne_zero n (sub_ne_zero.mpr hp))
      apply (hd.smul (hv p)).congr
      filter_upwards [continuousAt_id.eventually_ne hp] with w hw
      rw [hu w hw, mulVec_smul]
      rfl
  · intro z
    by_cases hz : z = a
    · subst z
      simp [ha, zero_pow (show n ≠ 0 by omega)]
    · rw [hu _ hz, smul_inv_smul₀ (pow_ne_zero n (sub_ne_zero.mpr hz))]

open Polynomial

private theorem remove_set (A : Atlas) (S : Set ℂ) (hs : S.Finite) :
    ∀ v, Regular A v → (∃ z, v z ≠ 0) → Vanishes v → {z | v z = 0} = S →
    ∃ (p : Polynomial ℂ) (u : ℂ → Vec), p.Monic ∧ Regular A u ∧ Vanishes u ∧
      (∀ z, u z ≠ 0) ∧ ∀ z, v z = p.eval z • u z := by
  induction S, hs using Set.Finite.induction_on with
  | empty =>
    intro v hv _ hi he
    refine ⟨1,v,monic_one,hv,hi,?_,by simp⟩
    intro z hz
    have h : z ∈ {w | v w = 0} := hz
    simp [he] at h
  | @insert a S ha _ ih =>
    intro v hv hn hi he
    have hz : v a = 0 := show a ∈ {w | v w = 0} by rw [he]; simp
    obtain ⟨n,u,-,hu,hua,hf⟩ := hv.remove hn hz
    have hs' : {z | u z = 0} = S := by
      ext z
      by_cases h : z = a
      · simp [h, hua, ha]
      have hmem := Set.ext_iff.mp he z
      simpa [hf, smul_eq_zero, sub_ne_zero.mpr h, h] using hmem
    obtain ⟨p,w,hp,hw,hwi,hwn,he'⟩ := ih u hu ⟨a,hua⟩ (hi.divide hf) hs'
    refine ⟨(X - C a)^n * p, w, ((monic_X_sub_C a).pow n).mul hp, hw, hwi, hwn, ?_⟩
    intro z
    rw [hf, he', smul_smul]
    simp

/-- Exact polynomial divisor, with nonzero normalized section at every
finite point and a positive, finite order at infinity. -/
theorem Regular.normalize (hv : Regular A v) (hn : ∃ z, v z ≠ 0) (hi : Vanishes v) :
    ∃ (p : Polynomial ℂ) (u : ℂ → Vec) (n : ℕ),
      p.Monic ∧ (∀ z, v z = p.eval z • u z) ∧ Regular A u ∧ (∀ z, u z ≠ 0) ∧
      1 ≤ n ∧ OrderAtInfinity u n := by
  obtain ⟨p,u,hp,hu,hui,hun,he⟩ := remove_set A _ (hv.finite_zeros hn hi) v hv hn hi rfl
  obtain ⟨n,hn',ho⟩ := hu.order ⟨0,hun 0⟩ hui
  exact ⟨p,u,n,hp,he,hu,hun,hn',ho⟩

end CriticalAMO.FrameSection
