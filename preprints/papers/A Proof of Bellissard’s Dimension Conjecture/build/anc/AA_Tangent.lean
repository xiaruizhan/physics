module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Laurent tangent vectors modulo constant conjugacy (K1)

The coefficients of a jet are ordered as the constant, positive and negative
coefficients of `δC - z • δP - z⁻¹ • δQ`. We work in the original standard frame;
there is no change of frame to assume in the application.
-/

@[expose] public section
noncomputable section

namespace CriticalAMO.Tangent

open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ
abbrev Jet := Mat × Mat × Mat

def c0 (e s t : ℂ) : Mat := !![e - s*t, s; -s, s*t]
def p0 (t : ℂ) : Mat := !![1, 0; t, 0]
def q0 (t : ℂ) : Mat := !![1, -t; 0, 0]

/-- Polarization of the determinant in dimension two. -/
def polar (A B : Mat) : ℂ :=
  A 1 1 * B 0 0 + A 0 0 * B 1 1 - A 0 1 * B 1 0 - A 1 0 * B 0 1

theorem polar_trace (A B : Mat) :
    polar A B = ((A.trace • (1 : Mat) - A) * B).trace := by
  simp [polar, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem polar_add (A B D : Mat) : polar A (B + D) = polar A B + polar A D := by
  simp [polar]; ring

theorem polar_smul (A B : Mat) (k : ℂ) : polar A (k • B) = k * polar A B := by
  simp [polar]; ring

/-- The two trace constraints and the five Laurent coefficients of
`tr((tr M • I - M) U)`, omitting the irrelevant minus signs at degrees ±1. -/
def conditions (C P Q : Mat) (U : Jet) : Prop :=
  U.2.1.trace = 0 ∧ U.2.2.trace = 0 ∧
  polar P U.2.1 = 0 ∧ polar Q U.2.2 = 0 ∧
  polar C U.2.1 + polar P U.1 = 0 ∧ polar C U.2.2 + polar Q U.1 = 0 ∧
  polar C U.1 + polar P U.2.2 + polar Q U.2.1 = 0

def V (C P Q : Mat) : Submodule ℂ Jet where
  carrier := {U | conditions C P Q U}
  zero_mem' := by simp [conditions, polar]
  add_mem' := by
    intro U W hU hW
    change conditions C P Q U at hU
    change conditions C P Q W at hW
    change conditions C P Q (U + W)
    obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇⟩ := hU
    obtain ⟨w₁,w₂,w₃,w₄,w₅,w₆,w₇⟩ := hW
    simp only [conditions, Prod.fst_add, Prod.snd_add, trace_add, polar_add,
      u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄, add_zero, true_and]
    exact ⟨by linear_combination u₅ + w₅, by linear_combination u₆ + w₆,
      by linear_combination u₇ + w₇⟩
  smul_mem' := by
    intro k U hU
    change conditions C P Q U at hU
    change conditions C P Q (k • U)
    obtain ⟨u₁,u₂,u₃,u₄,u₅,u₆,u₇⟩ := hU
    simp only [conditions, Prod.smul_fst, Prod.smul_snd, trace_smul, smul_eq_mul, polar_smul,
      u₁, u₂, u₃, u₄, ← mul_add, u₅, u₆, u₇, mul_zero, and_self]

theorem mem_V {C P Q : Mat} {U : Jet} : U ∈ V C P Q ↔ conditions C P Q U := Iff.rfl

def comm (H A : Mat) : Mat := H * A - A * H

def gauge (C P Q : Mat) : Mat →ₗ[ℂ] Jet where
  toFun H := (comm H C, comm H P, comm H Q)
  map_add' := by
    intro H K
    simp [comm, add_mul, mul_add, add_sub_add_comm]
  map_smul' := by
    intro k H
    simp [comm, smul_sub]

def G (C P Q : Mat) : Submodule ℂ Jet := LinearMap.range (gauge C P Q)

theorem gauge_apply (C P Q H : Mat) :
    gauge C P Q H = (comm H C, comm H P, comm H Q) := rfl

private theorem polar_comm (A B H : Mat) :
    polar A (comm H B) + polar B (comm H A) = 0 := by
  simp [polar, comm, Matrix.mul_apply, Fin.sum_univ_two]; ring

private theorem polar_comm_self (A H : Mat) : polar A (comm H A) = 0 := by
  linear_combination polar_comm A A H / 2

private theorem trace_comm (A H : Mat) : (comm H A).trace = 0 := by
  rw [comm, trace_sub, trace_mul_comm, sub_self]

theorem G_le_V (C P Q : Mat) : G C P Q ≤ V C P Q := by
  rintro _ ⟨H, rfl⟩
  rw [mem_V, gauge_apply]
  simp only [conditions, trace_comm, polar_comm_self, zero_add, polar_comm, and_self]

theorem mem_G_iff_traceless {C P Q : Mat} {U : Jet} :
    U ∈ G C P Q ↔ ∃ H, H.trace = 0 ∧ gauge C P Q H = U := by
  constructor
  · rintro ⟨H, rfl⟩
    refine ⟨H - (H.trace / 2) • (1 : Mat), ?_, ?_⟩
    · simp [trace_fin_two]
    · rw [map_sub, map_smul]
      simp [gauge_apply, comm]
  · rintro ⟨H, _, h⟩
    exact ⟨H, h⟩

/-- For a pure gauge this is s times the difference of the diagonal entries of H. -/
def rho (e s t : ℂ) (U : Jet) : ℂ :=
  U.1 0 1 + (2*s*t - e) * U.2.1 0 1

/-- Up to factors of s, read the two off-diagonal components of δQ after
eliminating δP and δC₁₂. At the Harper slice use tr δC as second coordinate. -/
def coords (e s t : ℂ) : Jet →ₗ[ℂ] ℂ × ℂ where
  toFun U := (s * (U.2.2 1 0 - U.2.1 1 0) - t * rho e s t U,
    if t = 0 then U.1.trace else s * (U.2.2 0 1 - U.2.1 0 1) + t * rho e s t U)
  map_add' := by
    intro U W
    by_cases h : t = 0 <;> simp [rho, h, trace_add] <;> try constructor
    all_goals ring
  map_smul' := by
    intro k U
    by_cases h : t = 0 <;> simp [rho, h] <;> try constructor
    all_goals ring

theorem coords_gauge (e s t : ℂ) (H : Mat) :
    coords e s t (gauge (c0 e s t) (p0 t) (q0 t) H) = 0 := by
  by_cases h : t = 0 <;>
    simp [coords, rho, gauge_apply, comm, c0, p0, q0, h, Matrix.mul_apply,
      Matrix.vecMul, dotProduct, trace_fin_two, Fin.sum_univ_two, Prod.mk_eq_zero] <;>
    try constructor
  all_goals ring

variable {e s t : ℂ} {U : Jet}

private def normalizer (e s t : ℂ) (U : Jet) : Mat :=
  !![rho e s t U / s, -U.2.1 0 1; U.2.1 1 0 + t * (rho e s t U / s), 0]

private theorem normalizer_spec (hs : s ≠ 0)
    (hU : U ∈ V (c0 e s t) (p0 t) (q0 t)) :
    let W := U - gauge (c0 e s t) (p0 t) (q0 t) (normalizer e s t U)
    W.2.1 = 0 ∧ W.1 0 1 = 0 := by
  obtain ⟨hp, _, hd, _⟩ := mem_V.mp hU
  simp [polar, p0, trace_fin_two] at hp hd
  dsimp only
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [normalizer, gauge_apply, p0, comm]
    all_goals first | linear_combination hp - hd | linear_combination hd
  · simp [normalizer, gauge_apply, c0, comm, rho]
    field_simp
    ring

private theorem zero_of_normal (hs : s ≠ 0) (hU : U ∈ V (c0 e s t) (p0 t) (q0 t))
    (hp : U.2.1 = 0) (hc : U.1 0 1 = 0) (hz : coords e s t U = 0) : U = 0 := by
  obtain ⟨_, ht, _, hq, h₁, h₂, h₃⟩ := mem_V.mp hU
  simp [polar, c0, p0, q0, trace_fin_two, hp, hc] at ht hq h₁ h₂ h₃
  have hq10 : U.2.2 1 0 = 0 := by
    have h := congrArg Prod.fst hz
    simpa [coords, rho, hp, hc, hs] using h
  simp [hq10] at hq
  have hq00 : U.2.2 0 0 = 0 := by linear_combination ht - hq
  simp [hq10, hq, hq00, h₁] at h₂ h₃
  have h := congrArg Prod.snd hz
  have hrest : U.1 0 0 = 0 ∧ U.1 1 0 = 0 ∧ U.2.2 0 1 = 0 := by
    by_cases h0 : t = 0
    · simp [coords, trace_fin_two, h₁, h0, hs] at h h₂ h₃
      exact ⟨h, h₃, h₂⟩
    · simp [coords, rho, h0, hp, hc, hs] at h
      simp [h, h0] at h₂
      simp [h, h₂, hs, h0] at h₃
      exact ⟨h₃, h₂, h⟩
  obtain ⟨hc00, hc10, hq01⟩ := hrest
  refine Prod.ext ?_ (Prod.ext hp ?_) <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hc00, hc, hc10, h₁, hq00, hq01, hq10, hq]

theorem gauge_of_coords_zero (hs : s ≠ 0)
    (hU : U ∈ V (c0 e s t) (p0 t) (q0 t)) (hz : coords e s t U = 0) :
    U ∈ G (c0 e s t) (p0 t) (q0 t) := by
  let H := normalizer e s t U
  have hg : gauge (c0 e s t) (p0 t) (q0 t) H ∈ G (c0 e s t) (p0 t) (q0 t) := ⟨H, rfl⟩
  obtain ⟨hp, hc⟩ := normalizer_spec hs hU
  refine ⟨H, (sub_eq_zero.mp (zero_of_normal hs
    (Submodule.sub_mem _ hU (G_le_V _ _ _ hg)) hp hc ?_)).symm⟩
  rw [map_sub, coords_gauge, hz, sub_zero]

theorem coords_zero_iff (hs : s ≠ 0) (hU : U ∈ V (c0 e s t) (p0 t) (q0 t)) :
    coords e s t U = 0 ↔ U ∈ G (c0 e s t) (p0 t) (q0 t) := by
  refine ⟨gauge_of_coords_zero hs hU, ?_⟩
  rintro ⟨H, rfl⟩
  exact coords_gauge e s t H

/-- Constant-conjugacy directions, as a submodule of the tangent space. -/
def gaugeIn (C P Q : Mat) : Submodule ℂ (V C P Q) :=
  (G C P Q).comap (V C P Q).subtype

/-- (K1), upper bound. Only nonvanishing of s is required, including at t=0. -/
theorem finrank_quotient_le_two (e t : ℂ) (hs : s ≠ 0) :
    Module.finrank ℂ ((V (c0 e s t) (p0 t) (q0 t)) ⧸
      gaugeIn (c0 e s t) (p0 t) (q0 t)) ≤ 2 := by
  let f := (coords e s t).comp (V (c0 e s t) (p0 t) (q0 t)).subtype
  let p := gaugeIn (c0 e s t) (p0 t) (q0 t)
  have he : p = f.ker := by
    ext W
    exact (coords_zero_iff hs W.property).symm
  have hi := LinearMap.ker_eq_bot.mp (p.ker_liftQ_eq_bot f he.le he.ge)
  simpa [Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hi

/-! ## Actual coordinate directions in the parameter surface -/

/-- The derivative of the triple `(c0, p0, q0)` along `(de,ds,dt)`. -/
def paramJet (s t de ds dt : ℂ) : Jet :=
  (!![de - ds*t - s*dt, ds; -ds, ds*t + s*dt], !![0, 0; dt, 0], !![0, -dt; 0, 0])

/-- This is the differential of `e*s*t + (1-t²)*(s²-1) = 0`. -/
theorem paramJet_mem (e s t de ds dt : ℂ)
    (h : s*t*de + (e*t + 2*s*(1-t^2))*ds + (e*s + 2*t*(1-s^2))*dt = 0) :
    paramJet s t de ds dt ∈ V (c0 e s t) (p0 t) (q0 t) := by
  simp [mem_V, conditions, polar, paramJet, c0, p0, q0, trace_fin_two]
  constructor
  all_goals first | linear_combination h | ring

theorem coords_paramJet (e s t de ds dt : ℂ) :
    coords e s t (paramJet s t de ds dt) =
      (-s*dt - t*ds, if t = 0 then de else -s*dt + t*ds) := by
  by_cases h : t = 0 <;> simp [coords, rho, trace_fin_two, paramJet, h]

/-- The horizontal derivative is ∂a for t≠0 and ∂e at the Harper slice. -/
def horizontal (e s t : ℂ) : Jet :=
  if t = 0 then paramJet s t 1 0 0 else
    paramJet s t (-(e*t + 2*s*(1-t^2))*Complex.I*s / (s*t)) (Complex.I*s) 0

/-- The ∂k derivative at fixed a when t≠0, and at fixed e at the Harper slice. -/
def vertical (e s t : ℂ) : Jet :=
  if t = 0 then paramJet s t 0 (-e*Complex.I/2) Complex.I else
    paramJet s t (-(e*s + 2*t*(1-s^2))*Complex.I / (s*t)) 0 Complex.I

theorem horizontal_mem (e t : ℂ) (_hs : s ≠ 0) :
    horizontal e s t ∈ V (c0 e s t) (p0 t) (q0 t) := by
  unfold horizontal
  split_ifs with h
  · apply paramJet_mem; simp [h]
  · apply paramJet_mem; field_simp [_hs]; ring

theorem vertical_mem (e t : ℂ) (hs : s ≠ 0) :
    vertical e s t ∈ V (c0 e s t) (p0 t) (q0 t) := by
  unfold vertical
  split_ifs with h
  · apply paramJet_mem; rw [h]; ring
  · apply paramJet_mem; field_simp; ring

def wedge (a b : ℂ × ℂ) : ℂ := a.1 * b.2 - a.2 * b.1

theorem coords_independent (e t : ℂ) (hs : s ≠ 0) :
    wedge (coords e s t (horizontal e s t)) (coords e s t (vertical e s t)) ≠ 0 := by
  by_cases h : t = 0
  · simp [horizontal, vertical, h, coords_paramJet, wedge, hs]
  · simp only [horizontal, vertical, ite_eq_right h, coords_paramJet, wedge]
    have hk : 2*t*s^2*Complex.I^2 ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h) (pow_ne_zero _ hs))
        (pow_ne_zero _ Complex.I_ne_zero)
    convert hk using 1
    ring

theorem exists_coords {a b : Jet}
    (h : wedge (coords e s t a) (coords e s t b) ≠ 0) (w : ℂ × ℂ) :
    ∃ u v : ℂ, coords e s t (u • a + v • b) = w := by
  let x := coords e s t a
  let y := coords e s t b
  refine ⟨wedge w y / wedge x y, wedge x w / wedge x y, ?_⟩
  rw [map_add, map_smul, map_smul]
  change (wedge w y / wedge x y) • x + (wedge x w / wedge x y) • y = w
  have hn : x.1 * y.2 - x.2 * y.1 ≠ 0 := h
  apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, wedge, div_mul_eq_mul_div, ← add_div, div_eq_iff hn] <;> ring

/-- Form of (K1) suitable for direct applications to a linear functional. -/
theorem span_mod_gauge (hs : s ≠ 0) (hU : U ∈ V (c0 e s t) (p0 t) (q0 t)) :
    ∃ u v : ℂ, U - (u • horizontal e s t + v • vertical e s t) ∈
      G (c0 e s t) (p0 t) (q0 t) := by
  obtain ⟨u, v, huv⟩ := exists_coords (coords_independent e t hs) (coords e s t U)
  refine ⟨u, v, gauge_of_coords_zero hs (Submodule.sub_mem _ hU
    (Submodule.add_mem _ (Submodule.smul_mem _ _ (horizontal_mem e t hs))
      (Submodule.smul_mem _ _ (vertical_mem e t hs)))) ?_⟩
  rw [map_sub, huv, sub_self]

/-- (K1) including both parameter directions at the Harper slice. -/
theorem finrank_quotient_eq_two (e t : ℂ) (hs : s ≠ 0) :
    Module.finrank ℂ ((V (c0 e s t) (p0 t) (q0 t)) ⧸
      gaugeIn (c0 e s t) (p0 t) (q0 t)) = 2 := by
  let f := (coords e s t).comp (V (c0 e s t) (p0 t) (q0 t)).subtype
  let p := gaugeIn (c0 e s t) (p0 t) (q0 t)
  have he : p = f.ker := by
    ext W
    exact (coords_zero_iff hs W.property).symm
  have hi := LinearMap.ker_eq_bot.mp (p.ker_liftQ_eq_bot f he.le he.ge)
  have ho : Function.Surjective (p.liftQ f he.le) := by
    intro w
    obtain ⟨u, v, huv⟩ := exists_coords (coords_independent e t hs) w
    exact ⟨p.mkQ ⟨_, Submodule.add_mem _ (Submodule.smul_mem _ u (horizontal_mem e t hs))
      (Submodule.smul_mem _ v (vertical_mem e t hs))⟩, huv⟩
  simpa [Module.finrank_prod] using (LinearEquiv.ofBijective _ ⟨hi, ho⟩).finrank_eq

/-- Two gauge-invariant functionals that vanish on the same non-gauge
deformation are proportional on the parameter plane. The displayed identity
does not require division by either horizontal response. -/
theorem same_kernel_direction (hs : s ≠ 0)
    (hU : U ∈ V (c0 e s t) (p0 t) (q0 t)) (hne : U ∉ G (c0 e s t) (p0 t) (q0 t))
    {f g : Jet →ₗ[ℂ] ℂ}
    (hf : G (c0 e s t) (p0 t) (q0 t) ≤ f.ker)
    (hg : G (c0 e s t) (p0 t) (q0 t) ≤ g.ker) (hfU : f U = 0) (hgU : g U = 0) :
    f (horizontal e s t) * g (vertical e s t) =
      g (horizontal e s t) * f (vertical e s t) := by
  obtain ⟨a, b, hab⟩ := span_mod_gauge hs hU
  have hf' := LinearMap.mem_ker.mp (hf hab)
  have hg' := LinearMap.mem_ker.mp (hg hab)
  simp only [map_sub, map_add, map_smul, smul_eq_mul, hfU, hgU, zero_sub, neg_eq_zero]
    at hf' hg'
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      intro h
      exact hne (by simpa [ha, h] using hab)
    apply mul_left_cancel₀ hb
    linear_combination f (horizontal e s t) * hg' - g (horizontal e s t) * hf'
  · apply mul_left_cancel₀ ha
    linear_combination g (vertical e s t) * hf' - f (vertical e s t) * hg'

end CriticalAMO.Tangent
