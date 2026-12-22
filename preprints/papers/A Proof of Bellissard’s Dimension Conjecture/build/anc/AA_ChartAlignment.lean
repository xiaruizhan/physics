module

public import AA_ChartGermUnique

/-! # Aligning the two real input bases

Away from the Harper line changing the simultaneous signs of s and k
is harmless. On the line we use the agreed representative s = -1.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartChoice
open Matrix Filter Metric SmoothCylinder GaussianEnd RealUpper
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' : ℝ} {s s' : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'} {J R : Mat}

def signBasis : Mat := !![1,0;0,-1]

theorem signBasis_real : signBasis.map (starRingEnd ℂ) = signBasis := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signBasis]

theorem signBasis_det : signBasis.det ≠ 0 := by simp [signBasis,det_fin_two]

theorem edge_flip (e : ℝ) (s : ℂ) (k : ℝ) (ξ : ℂ) :
    edge e (-s) (-k) ξ * signBasis = signBasis * edge e s k ξ := by
  have hb : base (-k) * signBasis = signBasis * base k := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [base,ConePositive.r,signBasis,Matrix.mul_apply,Fin.sum_univ_two]
  have hi : (base (-k))⁻¹ * signBasis = signBasis * (base k)⁻¹ := by
    have h₀ := congrArg (fun T : Mat => (base (-k))⁻¹ * T * (base k)⁻¹) hb.symm
    rw [← mul_assoc, mul_assoc _ (base k),mul_nonsing_inv _ (base_unit _),mul_one,
      ← mul_assoc,nonsing_inv_mul _ (base_unit _),one_mul] at h₀
    exact h₀
  have ht : LaurentEnd.transfer e (-s) (I*(-k : ℝ)) ξ * signBasis =
      signBasis * LaurentEnd.transfer e s (I*k) ξ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0,signBasis,
        Matrix.mul_apply,Fin.sum_univ_two,add_comm]
  simp only [edge,mul_assoc,hb,← mul_assoc (LaurentEnd.transfer _ _ _ _) signBasis,
    ht,← mul_assoc (base (-k))⁻¹ signBasis,hi]

theorem edge_harper_symm (e : ℝ) (ξ : ℂ) :
    edge e (-1) 0 ξ * signBasis = -(signBasis * edge (-e) (-1) 0 (-ξ)) := by
  have hh : edge e (-1) 0 ξ = -edge (-e) 1 0 (-ξ) := by
    have ht : LaurentEnd.transfer e (-1) (I*(0 : ℝ)) ξ =
        -LaurentEnd.transfer (-e : ℝ) 1 (I*(0 : ℝ)) (-ξ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0]
      ring
    rw [edge,ht,mul_neg,neg_mul,edge]
  rw [hh,neg_mul]
  simpa only [neg_neg,neg_zero] using congrArg Neg.neg (edge_flip (-e) (-1) 0 (-ξ))

theorem representative (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (h₀ : k = 0 → s = -1) (h₀' : k' = 0 → s' = -1)
    (hp : (s*(I*k),e) = (s'*(I*k'),e')) :
    ∃ J : Mat, J.det ≠ 0 ∧ J.map (starRingEnd ℂ) = J ∧
      ∀ ξ, edge e s k ξ * J = J * edge e' s' k' ξ := by
  obtain ⟨he,rfl⟩ := Prod.mk.inj hp
  have ha : |k| = |k'| := by simpa [norm_mul,hs,hs'] using congrArg norm he
  rcases abs_eq_abs.mp ha with rfl|rfl
  · have hu : s = s' := by
      by_cases hk : k = 0
      · rw [h₀ hk,h₀' hk]
      exact mul_right_cancel₀ (by simp [hk]) he
    subst s'
    exact ⟨1, by simp, by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h],
      fun _ => by simp⟩
  by_cases hk : k' = 0
  · subst k'
    rw [neg_zero] at *
    rw [h₀ rfl,h₀' rfl]
    exact ⟨1, by simp, by ext i j; by_cases h : i = j <;> simp [Matrix.one_apply,h],
      fun _ => by simp⟩
  have hu : s = -s' := by
    apply mul_right_cancel₀ (show I*(k' : ℂ) ≠ 0 by simp [hk])
    simpa using congrArg Neg.neg he
  subst s
  exact ⟨signBasis,signBasis_det,signBasis_real,edge_flip _ _ _⟩

theorem near_phase (hh : 0 < h) {P : ℂ → Prop} (hp : ∀ᶠ ξ in 𝓝 (0 : ℂ), P ξ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → P (phase z) := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (eventually_comap.mp
    (phase_tendsto.eventually (hp.filter_mono nhdsWithin_le_nhds)))
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (Reflected.radius_pos h Y))] with t ht z hz
  rw [mem_ball,dist_zero_right,← hz,Reflected.project_lt_iff hh] at ht
  exact hY _ ht.le z rfl

structure Aligned (c : Construction h e s k) (d : Construction h e' s' k')
    (J R : Mat) : Prop where
  inv : J.det ≠ 0
  real : J.map (starRingEnd ℂ) = J
  input : ∀ z, realTransfer e s k z * J = J * realTransfer e' s' k' z
  diag : Diag R
  top : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → J * d.D.F.E z = c.D.F.E z * R

theorem aligned (c : Construction h e s k) (d : Construction h e' s' k')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1) (h₀ : k = 0 → s = -1) (h₀' : k' = 0 → s' = -1)
    (hp : (s*(I*k),e) = (s'*(I*k'),e')) :
    ∃ J R, Aligned c d J R := by
  obtain ⟨J,hj,hr,hm⟩ := representative hs hs' h₀ h₀' hp
  obtain ⟨R,-,hdiag,he⟩ := relative_outer c d hd hj hm
  refine ⟨J,R,hj,hr,fun z => hm (phase z),hdiag,?_⟩
  filter_upwards [near_phase hh he,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (0 : ℂ) (lt_min c.D.pos d.D.pos))] with t ht hn z hz
  rw [mem_ball,dist_zero_right,← hz,lt_min_iff] at hn
  rw [d.split_top hn.2,c.split_top hn.1,← mul_assoc,ht z hz,mul_assoc,mul_assoc,hdiag]

theorem harper_signed_germ (c : Construction h e (-1) 0)
    (d : Construction h (-e) (-1) 0) (hd : Gauss.SmallDivisor h) :
    ∃ R : Mat, R.det ≠ 0 ∧ Diag R ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), signBasis * d.outer (-z) = c.outer z * R :=
  relative_signed_germ c d hd signBasis_det (edge_harper_symm e)

end CriticalAMO.Monodromy.ChartChoice
