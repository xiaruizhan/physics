module

public import AA_WronskianVisits
public import AA_GaussDyadic

/-! # The crossed recurrence, two scales and the critical logarithm -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Finset

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {z w : ι → ℂ}
  {u v : ι → ℝ} {D : ι → ι → ℝ} {r h C δ : ℝ} {Q P : ℕ}

structure Profile (S : Equiv.Perm ι) (h : ℝ) (z w : ι → ℂ)
    (D : ι → ι → ℝ) (u v : ι → ℝ) (δ C : ℝ) : Prop where
  left : Orbit S h z
  right : Orbit S h w
  up : ∀ i, 0 ≤ u i
  vp : ∀ j, 0 ≤ v j
  mass₁ : ∑ i, u i ^ 2 = 1
  mass₂ : ∑ j, v j ^ 2 = 1
  nonneg : 0 ≤ C
  bound : ∀ i j, D i j ≤ u i * v j
  move : ∀ i j, D i j ≤ D (S i) (S j) + C * (chord z w i j + δ) * (u i * v j)

def scaleCost (C : ℝ) := 6 + 12*C

theorem scaleCost_pos (hc : 0 ≤ C) : 0 < scaleCost C := by unfold scaleCost; positivity

variable (p : Profile S h z w D u v δ C)
include p

theorem Profile.one (a : Approx h Q) (hr : 0 < r) (hδ : δ ≤ r) :
    H (chord z w) D u v r / r ≤
      4*(1/(r*Q)) + (2+8*C) + 4*C*(r*Q) := by
  have hq := a.pos
  have hc := p.nonneg
  have hm (i j : ι) (hij : chord z w i j ≤ r) :
      D i j ≤ D (S i) (S j) + 2*C*r*(u i*v j) := by
    apply (p.move i j).trans
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg (p.up i) (p.vp j))
    rw [show 2*C*r = C*(r+r) by ring]
    exact mul_le_mul_of_nonneg_left (add_le_add hij hδ) hc
  have hb := diagonal_bound (p.left.invariant p.right) hq p.up p.vp p.mass₁ p.mass₂
    (by positivity) p.bound hm (p.left.visits p.right a hr.le)
  apply (div_le_div_of_nonneg_right hb hr.le).trans_eq
  field_simp
  ring

theorem Profile.Q6 (a : Approx h Q) (b : Approx h P)
    (hr : 0 < r) (hδ : δ ≤ r) (hl : 1/(P:ℝ) ≤ r) (hu : r ≤ 1/(Q:ℝ)) :
    H (chord z w) D u v r / r ≤ scaleCost C * (1 + min (1/(r*Q)) (r*P)) := by
  have hq := a.pos
  have hp := b.pos
  have hc := p.nonneg
  have hs := (scaleCost_pos hc).le
  rw [mul_add,mul_one,mul_min_of_nonneg _ _ hs,← min_add_add_left]
  unfold scaleCost
  apply le_min
  · apply (p.one a hr hδ).trans
    have h₁ := (le_div_iff₀ (by positivity : (0:ℝ) < Q)).mp hu
    nlinarith only [mul_le_mul_of_nonneg_left h₁ hc,hc,
      show 0 ≤ 1/(r*Q) by positivity,show 0 ≤ C*(1/(r*Q)) by positivity]
  apply (p.one b hr hδ).trans
  have h₂ := (div_le_iff₀ (by positivity : (0:ℝ) < P)).mp hl
  have h₃ : 1/(r*P) ≤ 1 := div_le_one_of_le₀ h₂ (by positivity)
  linarith only [hc,h₃,show 0 ≤ r*P by positivity,show 0 ≤ C*(r*P) by positivity]

theorem Profile.tiny (hq : 0 < Q)
    (hz : ∀ i, z i ^ Q = Complex.I) (hw : ∀ i, w i ^ Q = -Complex.I)
    (hr : r < 1/(Q:ℝ)) : H (chord z w) D u v r = 0 := by
  have hf (i j : ι) : ¬ chord z w i j ≤ r :=
    not_le_of_gt ((hr.trans_le (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2)
      (Nat.cast_nonneg Q))).trans_le (p.left.separation p.right hq hz hw i j))
  simp [H,near,hf]

def logCost (C K : ℝ) := (1+16*K) / Real.log 2 * scaleCost C

theorem Profile.Q7 {a q : ℕ → ℕ} {n N : ℕ} {K : ℝ}
    (d : Gauss.DenomData a q) (hn : 0 < n)
    (hz : ∀ i, z i ^ q n = Complex.I) (hw : ∀ i, w i ^ q n = -Complex.I)
    (ha : ∀ j ≤ n, Approx h (q j))
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (hC : ∀ m : ℕ, (∑ j ∈ range m, Real.sqrt (a j : ℝ)) ≤ K * m)
    (he : δ ≤ Gauss.dyad (N-1)) :
    (∑ i ∈ range N, H (chord z w) D u v (Gauss.dyad i) / Gauss.dyad i) ≤
      logCost C K * Real.log (32/δ) := by
  refine d.Q7 hn (scaleCost_pos p.nonneg).le hK hδ hC ?_ ?_ he
  · intro j hj r hr hl hu
    exact p.Q6 (ha j hj.le) (ha (j+1) hj) (hδ.trans_le hr) hr hl hu
  intro r _ hr
  rw [p.tiny (d.positive n) hz hw hr,zero_div]
  exact (scaleCost_pos p.nonneg).le

end CriticalAMO.Wronskian
