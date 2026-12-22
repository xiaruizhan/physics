module

public import AA_JetRigidity
public import AA_ConeBridge

/-! # A unique slope for the weak covariances of a critical Laurent matrix

Two possibly singular covariant measures give proportional responses.
Only one horizontal response needs to be nonzero for the identity.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ConeBridge
open MeasureTheory ConePairing
open Tangent (c0 p0 q0 horizontal vertical)

variable {α : Type*} [MeasurableSpace α] [MeasurableEq α]
  {z : α → ℂ} {T : α → α} {η e s t : ℂ} {A B N : α → Mat}
  {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem responses_proportional
    (b : Base z T η (c0 e s t) (p0 t) (q0 t) N) (hs : s ≠ 0)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0)
    (hA : Density A) (hB : Density B)
    (ca : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) N μ A)
    (cb : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) N ν B)
    (hn : L μ b hA (horizontal e s t) ≠ 0) :
    L μ b hA (horizontal e s t) * L ν b hB (vertical e s t) =
      L ν b hB (horizontal e s t) * L μ b hA (vertical e s t) := by
  have hb := balanced b hA ca
  have hm : Deformation.firstMode (c0 e s t) (p0 t) (q0 t) (half μ A)
      (pos μ z A) (second μ z A) η = 0 := second_relation b hA ca
  have hU := Deformation.jet_mem hb hm
  have hD := Tangent.horizontal_mem e t hs
  rw [← Deformation.horizontal_fixed e s t] at hD hn
  rw [horizontal_eq b hA (b.inverse_form h)] at hn
  have hne := Deformation.jet_not_gauge hb hD hn
  exact Tangent.same_kernel_direction hs hU hne (gauge_zero b hA ca)
    (gauge_zero b hB cb) (pairing_zero b hA hA ca ca) (pairing_zero b hA hB ca cb)

/-- If the responses annihilate two parameter velocities whose vertical
components are both 1, these velocities are identical. -/
theorem slope_unique
    (b : Base z T η (c0 e s t) (p0 t) (q0 t) N) (hs : s ≠ 0)
    (h : e*s*t + (1-t^2)*(s^2-1) = 0)
    (hA : Density A) (hB : Density B)
    (ca : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) N μ A)
    (cb : Covariant T (laurent z (c0 e s t) (p0 t) (q0 t)) N ν B)
    (hn : L μ b hA (horizontal e s t) ≠ 0)
    (hn' : L ν b hB (horizontal e s t) ≠ 0)
    {r q : ℂ}
    (hr : L μ b hA (r • horizontal e s t + vertical e s t) = 0)
    (hq : L ν b hB (q • horizontal e s t + vertical e s t) = 0) :
    r = q := by
  have he := responses_proportional b hs h hA hB ca cb hn
  rw [map_add, map_smul, smul_eq_mul] at hr hq
  apply mul_left_cancel₀ (mul_ne_zero hn hn')
  linear_combination L ν b hB (horizontal e s t) * hr -
    L μ b hA (horizontal e s t) * hq + he

end CriticalAMO.ConeBridge
