module

public import AA_WindingGraph
public import AA_OuterBarrier
import Mathlib.Tactic.Linarith

/-! # High input energy forces high output energy in two small finite charts -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Monodromy GaussianEnd RealUpper Tangent
open FrameSection (Vec)
open Monodromy.Exterior (coord)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {p q : Point} {h : ℝ}

private theorem row_bounds (hk : |p.k| ≤ 1) (x : ℝ) :
    |p.e| - 3 ≤ ‖p.matrix x 0 0‖ ∧ ‖p.matrix x 0 1‖ ≤ 2 ∧
    ‖p.matrix x 1 0‖ ≤ 2 ∧ ‖p.matrix x 1 1‖ ≤ 1 := by
  have hx : ‖phase x‖ = 1 := by simp [norm_phase]
  have ht : ‖I*(p.k:ℂ)‖ ≤ 1 := by simpa [norm_mul]
  have hb : ‖p.s*(I*p.k)‖ ≤ 1 := by rw [norm_mul,p.phase_unit,one_mul]; exact ht
  have ha : p.matrix x 0 0 = p.e - p.s*(I*p.k) - phase x - (phase x)⁻¹ := by
    simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0]
  have hc : p.matrix x 0 1 = p.s + (phase x)⁻¹*(I*p.k) := by
    simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0]
  have hd : p.matrix x 1 0 = -p.s - phase x*(I*p.k) := by
    simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0]
  have he : p.matrix x 1 1 = p.s*(I*p.k) := by
    simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0]
  rw [ha,hc,hd,he]
  refine ⟨?_,(norm_add_le _ _).trans ?_,(norm_sub_le _ _).trans ?_,hb⟩
  · have h₁ := norm_sub_norm_le (p.e:ℂ) (p.s*(I*p.k))
    have h₂ := norm_sub_norm_le (p.e-p.s*(I*p.k)) (phase x)
    have h₃ := norm_sub_norm_le (p.e-p.s*(I*p.k)-phase x) ((phase x)⁻¹)
    rw [Complex.norm_real,Real.norm_eq_abs] at h₁
    rw [norm_inv,hx,inv_one] at h₃
    linarith
  · rw [norm_mul,norm_inv,hx,inv_one,one_mul,p.phase_unit]
    linarith
  rw [norm_neg,norm_mul,hx,one_mul,p.phase_unit]
  linarith

private theorem cone_step (hk : |p.k| ≤ 1) (he : 8 ≤ |p.e|) (x : ℝ)
    (v : Vec) (hv : ‖v 1‖ ≤ ‖v 0‖) :
    (|p.e| - 5) * ‖v 0‖ ≤ ‖(p.matrix x *ᵥ v) 0‖ ∧
      ‖(p.matrix x *ᵥ v) 1‖ ≤ ‖(p.matrix x *ᵥ v) 0‖ := by
  obtain ⟨ha,hb,hc,hd⟩ := row_bounds hk x
  have hf : (|p.e| - 5) * ‖v 0‖ ≤ ‖(p.matrix x *ᵥ v) 0‖ := by
    have hu := norm_sub_norm_le (p.matrix x 0 0 * v 0) (-(p.matrix x 0 1 * v 1))
    rw [norm_neg,norm_mul,norm_mul,sub_neg_eq_add] at hu
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    linarith only [hu,hv,mul_le_mul_of_nonneg_right ha (norm_nonneg (v 0)),
      mul_le_mul_of_nonneg_right hb (norm_nonneg (v 1))]
  refine ⟨hf,le_trans ?_ hf⟩
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  linarith only [hv,mul_le_mul_of_nonneg_right hc (norm_nonneg (v 0)),
    mul_le_mul_of_nonneg_right hd (norm_nonneg (v 1)),
    mul_le_mul_of_nonneg_right he (norm_nonneg (v 0))]

private theorem expands_high (hk : |p.k| ≤ 1) (he : 8 ≤ |p.e|) (h : ℝ) :
    Expands h p.matrix (|p.e| - 5) := by
  refine ⟨![1,0],fun u hu h₀ n => ?_⟩
  have cone (m : ℕ) : (|p.e| - 5)^m ≤ ‖u m 0‖ ∧ ‖u m 1‖ ≤ ‖u m 0‖ := by
    induction m with
    | zero => simp [h₀]
    | succ m ih =>
      rw [Nat.cast_succ,hu,pow_succ']
      obtain ⟨ha,hb⟩ := cone_step hk he (0+(m:ℤ)*h) (u m) ih.2
      exact ⟨(mul_le_mul_of_nonneg_left ih.1 (by linarith : 0 ≤ |p.e|-5)).trans ha,hb⟩
  exact (cone n).1.trans (norm_le_pi_norm _ _)

private theorem step_growth (a : Monodromy.Step h p.matrix q.matrix) (hh : 0 < h)
    (hs : h < 1) (hp : |p.k| ≤ 1) (hq : |q.k| ≤ 1) :
    |p.e| ≤ 2*|q.e|+11 := by
  by_cases he : 8 ≤ |p.e|
  · obtain ⟨G⟩ := a.grid hh q.sl q.period
    have hu : 1 ≤ 2 * (|q.e| + 3) := by linarith [abs_nonneg q.e]
    have hd : 0 < |p.e| - 5 := by linarith
    have hg : Real.log (|p.e| - 5) ≤ h * Real.log (2 * (|q.e| + 3)) := by
      refine G.rate q.sl (expands_high hp he h) hd hu
        (fun x v => (action_bound _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((inv_norm_le (q.sl x)).trans (transfer_bound q.e q.phase_unit hq x))
        (by norm_num)) (norm_nonneg _)
    have hc := hg.trans (mul_le_of_le_one_left (Real.log_nonneg hu) hs.le)
    have hv := (Real.log_le_log_iff hd (zero_lt_one.trans_le hu)).mp hc
    linarith
  linarith [abs_nonneg q.e]

private theorem coord_abs {x y : Point} (he : coord x = coord y) :
    x.e = y.e ∧ |x.k| = |y.k| := by
  have hb : x.s*(I*x.k) = y.s*(I*y.k) := congrArg Prod.fst he
  exact ⟨congrArg Prod.snd he,by simpa [norm_mul,x.phase_unit,y.phase_unit] using congrArg norm hb⟩

theorem graph_growth (a : ChartGraph h (coord p) (.inl (coord q))) (hh : 0 < h)
    (hs : h < 1) (hp : |p.k| ≤ 1) (hq : |q.k| ≤ 1) : |p.e| ≤ 2*|q.e|+20 := by
  obtain ⟨u,v,hu,hv,H⟩ := Winding.graph_step a
  obtain ⟨hu₁,hu₂⟩ := coord_abs hu
  obtain ⟨hv₁,hv₂⟩ := coord_abs (x := v) (y := q) hv
  have hb := step_growth (p := u) (q := v) H hh hs (hu₂.trans_le hp) (hv₂.trans_le hq)
  rw [hu₁,hv₁] at hb
  linarith

end CriticalAMO.Stability
