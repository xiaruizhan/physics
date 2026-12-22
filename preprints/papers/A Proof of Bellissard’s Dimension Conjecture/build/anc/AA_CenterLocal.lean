module

public import AA_CenterReality
public import AA_CenterFlux
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Local graphs of actual centers from horizontal simplicity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Filter RotationJet Periodic
open scoped Topology ContDiff ComplexConjugate
open Complex (I)

variable {k x r ε : ℝ} {q : ℕ}

private theorem inv_real (F : ℝ →L[ℝ] ℝ) (h : F 1 ≠ 0) : F.IsInvertible := by
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := (F 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
  · ext
    change F ((F 1)⁻¹ • (1:ℝ)) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h]
  · ext
    change (F 1)⁻¹ * F 1 = 1
    exact inv_mul_cancel₀ h

theorem local_graph {Z : ℝ × ℝ → ℂ} (hZ : ContDiffAt ℝ ω Z (k,x))
    (hr : ∀ᶠ p in 𝓝 (k,x), conj (Z p) = Z p)
    (hz : Z (k,x) = 0)
    (hs : ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun y => Z (k,y)) d x) :
    ∃ g : ℝ → ℝ, g k = x ∧ ContDiffAt ℝ ω g k ∧
      (∀ᶠ y in 𝓝 k, Z (y,g y) = 0) ∧ (∀ᶠ p in 𝓝 (k,x), Z p = 0 ↔ g p.1 = p.2) := by
  let f := fun p => (Z p).re
  have hf : ContDiffAt ℝ ω f (k,x) := Complex.reCLM.contDiff.contDiffAt.comp _ hZ
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let L := (fderiv ℝ f (k,x)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)
  have hi : L.IsInvertible := by
    apply inv_real
    have hj : HasDerivAt (fun y => (k,y)) (0,1) x := by
      simpa using ((ContinuousLinearMap.inr ℝ ℝ ℝ).hasFDerivAt.hasDerivAt
        (x := x)).const_add (k,0)
    have hh := (hf.hasStrictFDerivAt_fderiv hn).hasFDerivAt.comp_hasDerivAt x hj
    have hD : HasDerivAt (fun y => Z (k,y)) ((L 1:ℝ):ℂ) x := by
      refine hh.ofReal_comp.congr_of_eventuallyEq ?_
      filter_upwards [hj.continuousAt.eventually hr] with y hy
      exact (Complex.conj_eq_iff_re.mp hy).symm
    obtain ⟨d, hd, hdx⟩ := hs
    intro h
    exact hd ((hdx.unique hD).trans (by rw [h, Complex.ofReal_zero]))
  let g := hf.implicitFunction hn hi
  have hg : g k = x := hf.implicitFunction_apply_self hn hi
  have hd : ContDiffAt ℝ ω g k := hf.contDiffAt_implicitFunction hn hi
  have hiff : ∀ᶠ p in 𝓝 (k,x), Z p = 0 ↔ g p.1 = p.2 := by
    filter_upwards [hr, hf.eventually_apply_eq_iff_implicitFunction hn hi] with p hp he
    apply Iff.trans _ he
    unfold f
    rw [hz, Complex.zero_re, ← Complex.ofReal_eq_zero, Complex.conj_eq_iff_re.mp hp]
  refine ⟨g, hg, hd, ?_, hiff⟩
  have ht : Tendsto (fun y => (y,g y)) (𝓝 k) (𝓝 (k,x)) := by
    simpa [hg] using tendsto_id.prodMk_nhds hd.continuousAt
  exact (ht.eventually hiff).mono fun _ he => he.mpr rfl

open Tangent (c0 p0 q0)
open Matrix

theorem center_analytic {u : ℝ × ℝ} {E S T : ℝ × ℝ → ℂ}
    (hE : ContDiffAt ℝ ω E u) (hS : ContDiffAt ℝ ω S u) (hT : ContDiffAt ℝ ω T u)
    (η : ℂ) (q : ℕ) :
    ContDiffAt ℝ ω (fun p => center η q (E p) (S p) (T p)) u := by
  let M := fun (p : ℝ × ℝ) => step (c0 (E p) (S p) (T p)) (p0 (T p)) (q0 (T p)) η 1
  have hM (j : ℕ) (a b : Fin 2) : ContDiffAt ℝ ω (fun p => M p j a b) u := by
    fin_cases a <;> fin_cases b <;>
      simp [M, step_eq, c0, p0, q0] <;> fun_prop
  have hD (n : ℕ) (a b : Fin 2) :
      ContDiffAt ℝ ω (fun p => leftProduct (M p) n a b) u := by
    induction n generalizing a with
    | zero => exact contDiffAt_const
    | succ n ih =>
      simp only [leftProduct, Matrix.mul_apply, Fin.sum_univ_two]
      exact ((hM n a 0).mul (ih 0)).add ((hM n a 1).mul (ih 1))
  unfold center
  simp only [trace_fin_two]
  exact ((hD q 0 0).add (hD q 1 1)).add contDiffAt_const

def value (C : Chart) (r : ℝ) (q : ℕ) (p : ℝ × ℝ) :=
  center (root r) q (C.energy p.2 p.1) (C.phase p.2 p.1) (I*p.1)

def LocalGraph (C : Chart) (r : ℝ) (q : ℕ) (x k : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g k = x ∧ ContDiffAt ℝ ω g k ∧
    (∀ᶠ y in 𝓝 k, value C r q (y,g y) = 0) ∧
    (∀ᶠ p in 𝓝 (k,x), value C r q p = 0 ↔ g p.1 = p.2)

@[local fun_prop] private theorem ofReal_ct {p : ℝ} :
    ContDiffAt ℝ ω Complex.ofReal p := Complex.ofRealCLM.contDiff.contDiffAt

theorem local_angle (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hk : k ≠ 0) (hz : value Angle.chart r q (k,x) = 0) :
    LocalGraph Angle.chart r q x k := by
  refine local_graph ?_ ?_ hz (center_simple_angle hq hη hk hz)
  · unfold value
    apply center_analytic
    · simp only [Angle.chart, Angle.energy]
      fun_prop (disch := assumption)
    · simp only [Angle.chart, Angle.phase, Circle.coe_exp]
      fun_prop
    · fun_prop
  · filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds hk)] with p hp
    exact center_real hq hη (Angle.surface hp p.2).1 (Angle.surface hp p.2).2

theorem energy_analytic (ε : ℝ) (hr : Energy.r x k ^ 2 < 1) (r : ℝ) (q : ℕ) :
    ContDiffAt ℝ ω (value (Energy.chart ε) r q) (k,x) := by
  unfold value
  apply center_analytic
  · simp only [Energy.chart]
    fun_prop
  · have hc : ContDiffAt ℝ ω (fun p : ℝ × ℝ => Energy.r p.2 p.1) (k,x) := by
      unfold Energy.r
      fun_prop (disch := positivity)
    simp only [Energy.chart, Energy.phase]
    fun_prop (disch := exact (sub_pos.mpr hr).ne')
  · fun_prop

private theorem phase_trig (y : ℝ) :
    Angle.phase y = (Real.cos y:ℂ) + Real.sin y * I := by
  rw [Angle.phase, Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

theorem energy_angle {u : ℝ} (hε : ε^2 = 1) (hk : k ≠ 0) (hr : Energy.r x k ^ 2 < 1)
    (hu : Angle.phase u = Energy.phase ε x k) :
    ∀ᶠ y in 𝓝 u, Energy.phase ε (Angle.energy y k) k = Angle.phase y := by
  have hcos : Real.cos u = ε * Real.sqrt (1-Energy.r x k^2) := by
    simpa [phase_trig, Energy.phase, ← Complex.ofReal_cos] using congrArg Complex.re hu
  have hpos : 0 < ε * Real.cos u := by
    rw [hcos, ← mul_assoc, ← pow_two, hε, one_mul]
    exact Real.sqrt_pos.mpr (sub_pos.mpr hr)
  have hc : Continuous (fun y => ε * Real.cos y) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
  have hr' : Energy.r (Angle.energy y k) k = Real.sin y := by
    unfold Energy.r Angle.energy
    field_simp
  have he : 1 - Real.sin y ^ 2 = (ε * Real.cos y)^2 := by
    rw [mul_pow, hε, one_mul]
    linarith [Real.sin_sq_add_cos_sq y]
  rw [Energy.phase, hr', he, Real.sqrt_sq hy.le, ← mul_assoc, ← pow_two,
    hε, one_mul, phase_trig]

theorem energy_simple (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hε : ε^2 = 1) (hr : Energy.r x k ^ 2 < 1)
    (hz : value (Energy.chart ε) r q (k,x) = 0) :
    ∃ d : ℂ, d ≠ 0 ∧ HasDerivAt (fun y => value (Energy.chart ε) r q (k,y)) d x := by
  have h := Energy.surface hε hr.le
  by_cases hk : k = 0
  · subst k
    have hs : Energy.phase ε x 0 ^2 = 1 := by simpa [Energy.chart, sub_eq_zero] using h.2
    obtain ⟨d, hne, hd⟩ := center_simple_harper hq hη h.1 hs (e := x)
      (by simpa [value, Energy.chart] using hz)
    exact ⟨d, hne, by simpa [value, Energy.chart, Energy.phase, Energy.r] using hd⟩
  obtain ⟨u, hu, hu'⟩ := center_angle hq hη hk h.2 hz
  change Angle.phase u = Energy.phase ε x k at hu
  have hE : Angle.energy u k = x := Complex.ofReal_injective hu'
  obtain ⟨d, hd, hD⟩ := center_simple_angle (u := u) hq hη hk
    (by rw [hu, hE]; exact hz)
  have hdE : DifferentiableAt ℝ (fun y => Angle.energy y k) u := by
    unfold Angle.energy
    fun_prop (disch := assumption)
  have hF : DifferentiableAt ℝ (fun y => value (Energy.chart ε) r q (k,y)) x :=
    ((energy_analytic ε hr r q).differentiableAt (by simp)).comp x
      (differentiableAt_const k |>.prodMk differentiableAt_id)
  refine ⟨_, ?_, hF.hasDerivAt⟩
  intro he
  have hF' := hF.hasDerivAt
  rw [he, ← hE] at hF'
  have hd' := hF'.scomp u hdE.hasDerivAt
  have heq : HasDerivAt (fun y => center (root r) q (Angle.energy y k)
      (Angle.phase y) (I*k)) 0 u := by
    rw [smul_zero] at hd'
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [energy_angle hε hk hr hu] with y hy
    simp only [Function.comp_def, value, Energy.chart, hy]
  exact hd (hD.unique heq)

theorem local_energy (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hε : ε^2 = 1) (hr : Energy.r x k ^ 2 < 1)
    (hz : value (Energy.chart ε) r q (k,x) = 0) :
    LocalGraph (Energy.chart ε) r q x k := by
  refine local_graph (energy_analytic ε hr r q) ?_ hz (energy_simple hq hη hε hr hz)
  have hc : Continuous (fun p : ℝ × ℝ => Energy.r p.2 p.1 ^ 2) :=
    (Energy.ct_r.comp (continuous_snd.prodMk continuous_fst)).pow 2
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hr)] with p hp
  exact center_real hq hη (Energy.surface hε hp.le).1 (Energy.surface hε hp.le).2

end CriticalAMO.Chambers
