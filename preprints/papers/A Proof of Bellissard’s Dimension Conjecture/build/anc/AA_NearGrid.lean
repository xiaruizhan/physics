module

public import AA_PassageLocal
public import AA_OuterBarrier
import Mathlib.Tactic.Linarith

/-! # Large energies in the bounded-coupling chart approach the puncture -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real LabelLattice PlaneWind Filter Monodromy
open scoped Topology

variable {h ε : ℝ} {x y : P}

theorem near_grid (he : 0 < ε) :
    ∃ R : ℝ, ∀ (h : ℝ) (p : Point), |p.k| ≤ 1 → R < |p.e| →
      ∃ j : Z, dist (pos h p) (embed j) < ε := by
  have ht : π/2 - 2*ε*arctan 4 < π/2 :=
    sub_lt_self _ (mul_pos (by positivity) (arctan_pos.mpr (by norm_num)))
  obtain ⟨T,hT⟩ := eventually_atTop.1 ((tendsto_arctan_atTop.mono_right
    nhdsWithin_le_nhds).eventually_const_lt ht)
  refine ⟨max T (4 / min ε (1/4)), fun h p hk hr => ?_⟩
  obtain ⟨hr₁,hr₂⟩ := max_lt_iff.mp hr
  have ht' := hT |p.e| hr₁.le
  have hb := Monodromy.energy_times_height p.phase_unit p.surface hk
  have hy : |height p.k| < min ε (1/4) := by
    have hm := (div_lt_iff₀ (by positivity : 0 < min ε (1/4))).mp hr₂
    have hv := coupling_lower (height_small hk)
    rw [coupling_height] at hv
    exact hv.trans_lt (lt_of_mul_lt_mul_left (hb.trans_lt hm) (abs_nonneg _))
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  have ha := xi_identity h p
  rw [E_center hy₂.le] at ha
  have hu : |arctan p.e| = arctan |p.e| := by
    rcases le_total 0 p.e with hu|hu
    · rw [abs_of_nonneg hu,abs_of_nonneg (arctan_nonneg.mpr hu)]
    rw [abs_of_nonpos hu,arctan_neg,abs_of_nonpos ((arctan_mono hu).trans_eq arctan_zero)]
  rw [← hu,← ha,abs_mul,abs_of_pos (cap_pos _)] at ht'
  have hv : 1 - 2*ε < |1-2*xi h p| := by
    apply lt_of_mul_lt_mul_right _ (cap_pos (height p.k)).le
    linarith [cap_upper (height p.k),
      mul_le_mul_of_nonneg_left (cap_lower (height p.k)) (by positivity : 0 ≤ 2*ε)]
  have hx := xi_abs h p
  have hw : ∃ i : ℤ, |signX h p - i| < ε := by
    have hw := xi_mem h p
    rcases le_total 0 (1-2*xi h p) with ht|ht
    · rw [abs_of_nonneg ht] at hv
      exact ⟨0,by rw [Int.cast_zero,sub_zero,hx]; linarith⟩
    rw [abs_of_nonpos ht] at hv
    rcases le_total 0 (signX h p) with hm|hm
    · rw [abs_of_nonneg hm] at hx
      exact ⟨1,by rw [Int.cast_one,abs_lt]; constructor <;> linarith [hw.2]⟩
    rw [abs_of_nonpos hm] at hx
    exact ⟨-1,by rw [Int.cast_neg,Int.cast_one,abs_lt]; constructor <;> linarith [hw.2]⟩
  obtain ⟨i,hi⟩ := hw
  exact ⟨(i,0),by simpa [Prod.dist_eq,Real.dist_eq,embed,pos,max_lt_iff] using And.intro hi hy₁⟩

theorem equiv.near (ha : equiv x y) (hx : ∃ j, dist x (embed j) < ε) :
    ∃ j, dist y (embed j) < ε := by
  obtain ⟨k,hk⟩ := hx
  obtain ⟨j,rfl|rfl⟩ := ha
  · refine ⟨k+j,?_⟩
    rwa [show embed (k+j) = embed k + embed j by ext <;> simp [embed], dist_add_right]
  refine ⟨-k+j,?_⟩
  rwa [show embed (-k+j) = -embed k + embed j by ext <;> simp [embed],dist_add_right,dist_neg_neg]

end CriticalAMO.Winding.Decode
