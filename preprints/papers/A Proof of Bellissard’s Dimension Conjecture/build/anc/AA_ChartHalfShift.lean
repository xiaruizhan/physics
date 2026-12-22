module

public import AA_ChartHalfBasis

/-! # A half-shift interchanges the two input signs (U47)

We work in the fixed real bases. Only agreement of the intrinsic
input points up to sign is required.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartChoice
open Matrix Filter SmoothCylinder GaussianEnd RealUpper
open Complex (I)
open Tangent (Mat)
open AntiRigidity (front front_top Top)
open ChartTransition (Complement coordinate halfGauge swap)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise Real

variable {h e k e' k' : ℝ} {s s' : ℂ}
    {c : Construction h e s k} {d : Construction h e' s' k'} {J R : Mat} {A W : ℂ → Mat}

theorem edge_neg (e : ℝ) (s : ℂ) (k : ℝ) (ξ : ℂ) :
    edge e s k ξ = -edge (-e) (-s) k (-ξ) := by
  have ht : LaurentEnd.transfer e s (I*k) ξ =
      -LaurentEnd.transfer (-e : ℝ) (-s) (I*k) (-ξ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LaurentEnd.transfer,ConePairing.laurent,Tangent.c0,Tangent.p0,Tangent.q0] <;> ring
  rw [edge,ht,mul_neg,neg_mul,edge]

theorem signed_representative (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1)
    (h₀ : k = 0 → s = -1) (h₀' : k' = 0 → s' = -1)
    (hp : -(s*(I*k),e) = (s'*(I*k'),e')) :
    ∃ J : Mat, J.det ≠ 0 ∧ J.map (starRingEnd ℂ) = J ∧
      ∀ ξ, edge e s k ξ * J = -(J * edge e' s' k' (-ξ)) := by
  obtain ⟨he,rfl⟩ := Prod.mk.inj hp
  by_cases hk : k = 0
  · have hn : k' = 0 := by
      simpa [hk,norm_mul,hs'] using (congrArg norm he).symm
    rw [h₀ hk,h₀' hn,hk,hn]
    exact ⟨signBasis,signBasis_det,signBasis_real,edge_harper_symm e⟩
  obtain ⟨J,hj,hr,hm⟩ := representative (s := -s) (by simp [hs]) hs'
    (fun hx => (hk hx).elim) h₀' (e := -e) (e' := -e) (by rw [neg_mul,he])
  refine ⟨J,hj,hr,fun ξ => ?_⟩
  rw [edge_neg e,neg_mul,hm]

theorem phase_sub_half (z : ℂ) : phase (z-1/2) = -phase z := by
  simpa using (congrArg Neg.neg (RealWinding.phase_half (z-1/2))).symm

theorem project_sub_half (h : ℝ) (z : ℂ) : project h (z-1/2) = project h z / half h 1 := by
  rw [project_exp,project_exp,half,← Complex.exp_sub]
  congr 1
  ring

def multiplier (h : ℝ) := gaussian h (-1/2) / gaussian h 0

theorem multiplier_ne (h : ℝ) : multiplier h ≠ 0 :=
  div_ne_zero (gaussian_ne h _) (gaussian_ne h _)

theorem gaussian_sub_half (h : ℝ) (z : ℂ) :
    gaussian h (z-1/2) = gaussian h z / half h z * multiplier h := by
  rw [multiplier,gaussian,gaussian,gaussian,gaussian,half,
    ← Complex.exp_sub,← Complex.exp_sub,← Complex.exp_add]
  congr 1
  unfold exponent
  ring

structure Signed (c : Construction h e s k) (d : Construction h e' s' k')
    (J R : Mat) : Prop where
  inv : J.det ≠ 0
  real : J.map (starRingEnd ℂ) = J
  edge_eq : ∀ ξ, edge e s k ξ * J = -(J * edge e' s' k' (-ξ))
  reg : R.det ≠ 0
  diag : Diag R
  germ : ∀ᶠ ξ in 𝓝 (0 : ℂ), J * d.outer (-ξ) = c.outer ξ * R

theorem signed (c : Construction h e s k) (d : Construction h e' s' k')
    (hd : Gauss.SmallDivisor h)
    (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1) (h₀ : k = 0 → s = -1) (h₀' : k' = 0 → s' = -1)
    (hp : -(s*(I*k),e) = (s'*(I*k'),e')) : ∃ J R, Signed c d J R := by
  obtain ⟨J,hj,hr,hm⟩ := signed_representative hs hs' h₀ h₀' hp
  obtain ⟨R,hR,hdiag,he⟩ := relative_signed_germ c d hd hj hm
  exact ⟨J,R,hj,hr,hm,hR,hdiag,he⟩

def back (J : Mat) (A : ℂ → Mat) (z : ℂ) := J * A (z-1/2)

namespace Signed
variable (a : Signed c d J R)
include a

theorem back_shift (b : Lift h (realTransfer e' s' k') A) :
    Lift h (-realTransfer e s k) (back J A) where
  entire := entire_mul (differentiable_const J)
    (b.entire.comp (show Differentiable ℂ (fun z : ℂ => z-1/2) by fun_prop))
  det z := by simp only [back,det_mul,b.det]
  inv z := by simp only [back,det_mul]; exact mul_ne_zero a.inv (b.inv _)
  real z := by
    rw [back,back,Matrix.map_mul,a.real,← b.real (z-1/2)]
    simp [show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  input z := by
    have ht : -(realTransfer e s k z) * J = J * realTransfer e' s' k' (z-1/2) := by
      change -(edge e s k (phase z)) * J = J * edge e' s' k' (phase (z-1/2))
      rw [phase_sub_half,neg_mul,a.edge_eq,neg_neg]
    rw [back,add_sub_right_comm,b.input,← mul_assoc,← ht,mul_assoc,back,Pi.neg_apply]

theorem back_front (hh : 0 < h) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t →
      J * d.D.F.E (z-1/2) =
        front c z * (R * GaussianEnd.diag (multiplier h)) := by
  filter_upwards [near_phase hh a.germ,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) (lt_min c.D.pos d.D.pos))] with t ht hn z hz
  rw [Metric.mem_ball,dist_zero_right,← hz,lt_min_iff] at hn
  have hy : ‖project h (z-1/2)‖ < d.D.δ := by
    simpa [Reflected.norm_project] using hn.2
  rw [d.split_top hy,front_top c z hn.1,phase_sub_half,gaussian_sub_half,
    ← mul_assoc,ht z hz,diag_mul]
  rw [mul_assoc,← mul_assoc R,← a.diag]
  simp only [mul_assoc]

theorem back_top (hh : 0 < h) (hw : d.IsOrdinary W) :
    ∃ V, Top c (back J (d.D.F.lift W)) V := by
  refine ⟨fun t => R * GaussianEnd.diag (multiplier h) * W (t / half h 1),
    analytic_matrix_mul analyticAt_const ((hw.near_top d.N).comp_of_eq
      (f := fun t => t / half h 1) (by fun_prop) (zero_div _)),?_,?_⟩
  · simp [det_mul,hw.det,det_diag (multiplier_ne h),a.reg]
  filter_upwards [a.back_front hh] with t ht z hz
  rw [back,SmoothCylinder.Frame.lift,← mul_assoc,ht z hz,project_sub_half,hz,mul_assoc]

end Signed

theorem top_complement (a : Lift h (-realTransfer e s k) A) (hw : Top c A W) :
    Complement c.D.F A := by
  refine ⟨a.entire,a.inv,a.input,⟨W,hw.analytic,hw.unit,?_⟩,
    ⟨ChartTransition.lower W,?_,?_,?_⟩⟩
  · filter_upwards [hw.factor] with w ht z hz
    have hu : coordinate 1 (half h z)⁻¹ (half h z) * halfGauge (half h z) = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [coordinate,halfGauge,Matrix.mul_apply,Fin.sum_univ_two,half_ne]
    rw [ht z hz,front,← mul_assoc (c.D.F.E z)⁻¹,← mul_assoc (c.D.F.E z)⁻¹,
      nonsing_inv_mul _ (by simp [c.D.F.unimodular]),one_mul,← mul_assoc,hu,one_mul]
  · exact analytic_matrix_mul analyticAt_const (Reflected.mirror_analytic
      (by simpa using hw.analytic))
  · have hu : swap.det ≠ 0 := by simp [swap,det_fin_two]
    rw [ChartTransition.lower,det_mul]
    apply mul_ne_zero hu
    rw [show (Reflected.mirror W 0).det = conj (W 0).det by
      simp [Reflected.mirror,det_fin_two]]
    simpa using hw.unit
  obtain ⟨δ,hδ,hg⟩ := c.N.top
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_conj.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with w hw
    simpa using hw
  filter_upwards [hc.eventually hw.factor,mem_nhdsWithin_of_mem_nhds
    (Metric.ball_mem_nhds (0 : ℂ) hδ)] with w ht hn z hz
  have ht' : project h (conj z) = conj w := by
    rw [SmoothCylinder.Frame.project_conj,FrameWronskian.reflect,← hz,map_inv₀]
  rw [Metric.mem_ball,dist_zero_right] at hn
  have hi := (hg (conj z) (by rwa [ht',Complex.norm_conj])).2
  rw [starRingEnd_self_apply] at hi
  have hu : coordinate 0 (half h z) (half h z)⁻¹ *
      (swap * (halfGauge (half h (conj z))).map (starRingEnd ℂ)) = swap := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinate,halfGauge,swap,half_conj,FrameWronskian.reflect,Matrix.mul_apply,
        Matrix.vecMul,dotProduct,Fin.sum_univ_two,half_ne]
  rw [← a.real z,ht _ ht',front,Matrix.map_mul,Matrix.map_mul,← hi,
    ← mul_assoc (c.D.F.E z)⁻¹,← mul_assoc (c.D.F.E z)⁻¹,
    nonsing_inv_mul _ (by simp [c.D.F.unimodular]),one_mul,
    ← mul_assoc swap,← mul_assoc,hu,ChartTransition.lower,Reflected.mirror]

theorem complement_basis {X : Mat} (ha : Complement c.D.F A) (hx : X.det ≠ 0) :
    Complement c.D.F (fun z => A z * X) := by
  obtain ⟨W,hw,hw₀,he⟩ := ha.top
  obtain ⟨V,hv,hv₀,hf⟩ := ha.bottom
  refine ⟨entire_mul ha.entire (differentiable_const X),fun z => by
    rw [det_mul]; exact mul_ne_zero (ha.det z) hx,
    fun z => by rw [ha.input,mul_assoc],
    ⟨fun w => W w * X,analytic_matrix_mul hw analyticAt_const,
      by rw [det_mul]; exact mul_ne_zero hw₀ hx,?_⟩,
    ⟨fun w => V w * X,analytic_matrix_mul hv analyticAt_const,
      by rw [det_mul]; exact mul_ne_zero hv₀ hx,?_⟩⟩
  · filter_upwards [he] with t ht z hz
    rw [← ht z hz,mul_assoc,mul_assoc]
  filter_upwards [hf] with t ht z hz
  rw [← ht z hz,mul_assoc,mul_assoc,mul_assoc]

theorem Signed.back_complement (a : Signed c d J R) (hh : 0 < h) (hw : d.IsOrdinary W) :
    Complement c.D.F (back J (d.D.F.lift W)) := by
  obtain ⟨V,hv⟩ := a.back_top hh hw
  exact top_complement (a.back_shift (ordinary_lift hw)) hv

theorem Signed.reciprocal {V : ℂ → Mat} {E E' : ℝ} {u t u' t' : ℂ} {X Y : Mat}
    (a : Signed c d J R) (hh : 0 < h) (hv : d.IsOrdinary V)
    (p : ChartTransition.Standard c.D.F W E u t X)
    (q : ChartTransition.Standard d.D.F V E' u' t' Y) :
    (u*t)*(u'*t') = half h 1 := by
  have hb := complement_basis (a.back_complement hh hv) q.inv
  refine p.reciprocal (E' := E') c.N.freq hb q.conjugate ?_
  intro z
  have ho := congrArg (fun T : Mat => J * T) (q.output (z-1/2))
  simpa only [ChartTransition.inBasis,back,mul_assoc,add_sub_right_comm,project_sub_half]
    using ho

end CriticalAMO.Monodromy.ChartChoice
