module

public import AA_PotentialCompact
public import AA_MoreraLimit

/-! # The Fredholm problem for a smooth rank-two frame

We solve (I-K)u=c on a disk containing the coefficient's support. The
coefficient A in this file includes the factor 2i of MoreraLimit.dbar.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open MeasureTheory Metric Set Filter Topology CauchyCut Tangent Matrix
open scoped Matrix.Norms.Elementwise BoundedContinuousFunction
open Complex (I)

abbrev Col := Fin 2 → ℂ

structure Problem where
  R : ℝ
  pos : 0 < R
  A : ℂ → Mat
  cont : Continuous A
  outside : ∀ z, R < ‖z‖ → A z = 0

namespace Problem
variable (p : Problem)

abbrev disk := closedBall (0:ℂ) p.R
abbrev Space := (p.disk : Type) →ᵇ Col

theorem compact : IsCompact p.disk := isCompact_closedBall _ _

def project (z : ℂ) : p.disk :=
  ⟨(p.R / max p.R ‖z‖) • z,by
    have hm := lt_of_lt_of_le p.pos (le_max_left p.R ‖z‖)
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (div_pos p.pos hm),div_mul_eq_mul_div,div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) p.pos.le⟩

theorem project_cont : Continuous p.project := by
  apply Continuous.subtype_mk
  exact (continuous_const.div (continuous_const.max continuous_norm)
    (fun z => (lt_of_lt_of_le p.pos (le_max_left p.R ‖z‖)).ne')).smul continuous_id

@[simp] theorem project_val (z : p.disk) : p.project z = z := by
  have hh : ‖(z:ℂ)‖ ≤ p.R := by simpa only [disk,mem_closedBall,dist_zero_right] using z.2
  apply Subtype.ext
  simp [project,max_eq_left hh,p.pos.ne']

def factor : ℂ := -(2 * I * (total : ℂ))⁻¹

def rhs (u : p.Space) (i : Fin 2) (z : ℂ) : ℂ :=
  factor * (p.A z *ᵥ u (p.project z)) i

theorem rhs_out (u : p.Space) (i : Fin 2) (z : ℂ) (hz : z ∉ p.disk) :
    p.rhs u i z = 0 := by
  have h : p.R < ‖z‖ := by simpa [disk] using hz
  simp [rhs,p.outside z h]

theorem rhs_cont (u : p.Space) (i : Fin 2) : Continuous (p.rhs u i) := by
  have h := p.project_cont
  have hu := u.continuous
  have ha := p.cont
  unfold rhs Matrix.mulVec dotProduct
  fun_prop

theorem rhs_compact (u : p.Space) (i : Fin 2) : HasCompactSupport (p.rhs u i) :=
  HasCompactSupport.intro p.compact (p.rhs_out u i)

def transform (u : p.Space) : p.Space :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x i => potential (p.rhs u i) x, continuous_pi fun i =>
      (continuous_potential (p.rhs_cont u i) (p.rhs_compact u i)).comp continuous_subtypeVal⟩

theorem transform_point (u : p.Space) (x : p.disk) (i : Fin 2) :
    p.transform u x i = potential (p.rhs u i) x := rfl

theorem isCompact_transform : IsCompactOperator p.transform := by
  obtain ⟨C,hC⟩ := p.compact.exists_bound_of_continuousOn p.cont.continuousOn
  apply compact_vector_potential _ p.compact (M := ‖factor‖ * (2 * max 0 C)) (by positivity)
  intro u hu i
  refine ⟨p.rhs u i,⟨p.rhs_cont u i,p.rhs_out u i,?_⟩,fun _ => rfl⟩
  intro z
  by_cases hz : z ∈ p.disk
  · have hb (k : Fin 2) : ‖p.A z i k * u (p.project z) k‖ ≤ max 0 C := by
      rw [norm_mul]
      have he : ‖p.A z i k‖ ≤ max 0 C := (Matrix.norm_apply_le_norm _).trans
        ((hC z hz).trans (le_max_right _ _))
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm _ k).trans
        ((u.norm_coe_le_norm _).trans hu))).trans he
    rw [rhs,norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb 0) (hb 1))
  · rw [p.rhs_out u i z hz,norm_zero]
    positivity

theorem pot_limit (u : p.Space) (i : Fin 2) (x : p.disk) :
    Tendsto (fun n => pot (p.rhs u i) (rad n) x) atTop (𝓝 (p.transform u x i)) :=
  (potential_limit (p.rhs_cont u i) (p.rhs_compact u i)).tendsto_at x

theorem transform_add (u v : p.Space) : p.transform (u+v) = p.transform u + p.transform v := by
  ext x i
  apply tendsto_nhds_unique (p.pot_limit (u+v) i x)
  apply ((p.pot_limit u i x).add (p.pot_limit v i x)).congr'
  refine .of_forall fun n => ?_
  simp only [pot]
  rw [← integral_add (pot_integrable (p.rhs_cont u i) (p.rhs_compact u i) _ _)
    (pot_integrable (p.rhs_cont v i) (p.rhs_compact v i) _ _)]
  apply integral_congr_ae
  exact .of_forall fun t => by simp [rhs,mulVec_add,mul_add,add_mul]

theorem transform_smul (c : ℂ) (u : p.Space) :
    p.transform (c • u) = c • p.transform u := by
  ext x i
  apply tendsto_nhds_unique (p.pot_limit (c • u) i x)
  apply ((p.pot_limit u i x).const_mul c).congr'
  refine .of_forall fun n => ?_
  simp only [pot]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun t => ?_
  simp [rhs,mulVec_smul]
  ring

def linear : p.Space →ₗ[ℂ] p.Space where
  toFun := p.transform
  map_add' := p.transform_add
  map_smul' := p.transform_smul

def op : p.Space →L[ℂ] p.Space :=
  ⟨p.linear,IsCompactOperator.continuous (f := p.linear) p.isCompact_transform⟩

theorem compact_op : IsCompactOperator p.op := p.isCompact_transform

def Solution (c : Col) (u : p.Space) : Prop :=
  ∀ x, u x = c + p.transform u x

theorem alternative :
    (∃ u : p.Space, p.Solution 0 u ∧ u ≠ 0) ∨ (∀ c, ∃ u : p.Space, p.Solution c u) := by
  rcases p.compact_op.hasEigenvalue_or_mem_resolventSet (one_ne_zero (α := ℂ)) with he|hr
  · obtain ⟨u,hu,hne⟩ := he.exists_hasEigenvector
    have he' : p.transform u = u := by
      simpa using! Module.End.mem_eigenspace_iff.mp hu
    exact .inl ⟨u,fun x => by rw [he',zero_add],hne⟩
  · rw [spectrum.mem_resolventSet_iff,map_one,ContinuousLinearMap.isUnit_iff_bijective] at hr
    right
    intro c
    obtain ⟨u,hu⟩ := hr.2 (BoundedContinuousFunction.const _ c)
    refine ⟨u,fun x => ?_⟩
    change u - p.transform u = _ at hu
    have h := congrArg (fun f : p.Space => f x) (sub_eq_iff_eq_add.mp hu)
    exact h

def extend (c : Col) (u : p.Space) (z : ℂ) (i : Fin 2) : ℂ :=
  c i + potential (p.rhs u i) z

def approx (c : Col) (u : p.Space) (n : ℕ) (z : ℂ) (i : Fin 2) : ℂ :=
  c i + pot (p.rhs u i) (rad n) z

variable {p} {c : Col} {u : p.Space}

theorem Solution.eq_on (h : p.Solution c u) (x : p.disk) :
    p.extend c u x = u x := (h x).symm

theorem Solution.nonzero (h : p.Solution c u) (hu : u ≠ 0) : p.extend c u ≠ 0 := by
  intro hz
  apply hu
  ext x i
  rw [← h.eq_on x,hz]
  rfl

theorem Solution.force (h : p.Solution c u) (i : Fin 2) (z : ℂ) :
    2 * I * ((total : ℂ) * p.rhs u i z) = -(p.A z *ᵥ p.extend c u z) i := by
  by_cases hz : z ∈ p.disk
  · have he : p.extend c u z = u (p.project z) := by
      have : p.project z = ⟨z,hz⟩ := p.project_val ⟨z,hz⟩
      rw [this]
      exact h.eq_on ⟨z,hz⟩
    have ht : (total : ℂ) ≠ 0 := by exact_mod_cast total_pos.ne'
    rw [he,rhs,factor]
    field_simp
  · have ho : p.R < ‖z‖ := by simpa [disk] using hz
    simp [p.rhs_out u i z hz,p.outside z ho]

end Problem
end CriticalAMO.Frame
