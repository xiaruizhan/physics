module

public import AA_Tangent
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Morera for approximate solutions of the Cauchy–Riemann equations

The compact-rectangle passage in Frame §2.  The two locally uniform
limits are independent: the functions converge and their defects vanish.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.MoreraLimit
open Filter MeasureTheory Set
open Complex (I Rectangle)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {ι : Type*} {l : Filter ι} {f : ℂ → E} {F : ι → ℂ → E} {U : Set ℂ}

/-- The defect is 2i ∂̄ rather than ∂̄ itself, as in the rectangle formula. -/
def dbar (f : ℂ → E) (z : ℂ) := I • fderiv ℝ f z 1 - fderiv ℝ f z I

private theorem scale {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ε / (L+1) * L < ε := by
  have hp : 0 < L+1 := by positivity
  calc
    ε / (L+1) * L < ε / (L+1) * (L+1) :=
      mul_lt_mul_of_pos_left (by linarith) (div_pos hε hp)
    _ = ε := div_mul_cancel₀ _ hp.ne'

/-- Convergence of integrals along any of the four sides, including
reversed intervals and zero-length sides. -/
theorem segment {a b : ℝ} {g : ℝ → ℂ}
    (hg : Continuous g) (hm : MapsTo g (uIcc a b) U)
    (hF : ∀ᶠ n in l, ContinuousOn (F n) U) (hf : ContinuousOn f U)
    (hlim : TendstoUniformlyOn F f l U) :
    Tendsto (fun n => ∫ x in a..b, F n (g x)) l (𝓝 (∫ x in a..b, f (g x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hu := Metric.tendstoUniformlyOn_iff.mp hlim (ε/(|b-a|+1)) (by positivity)
  filter_upwards [hF, hu] with n hn hn'
  have hi : IntervalIntegrable (fun x => f (g x)) volume a b :=
    (hf.comp hg.continuousOn hm).intervalIntegrable
  have hj : IntervalIntegrable (fun x => F n (g x)) volume a b :=
    (hn.comp hg.continuousOn hm).intervalIntegrable
  rw [dist_comm, dist_eq_norm, ← intervalIntegral.integral_sub hi hj]
  refine lt_of_le_of_lt ?_ (scale hε (abs_nonneg (b-a)))
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  simpa only [dist_eq_norm] using (hn' (g x) (hm (uIoc_subset_uIcc hx))).le

private theorem mem_rectangle {z w : ℂ} {x y : ℝ}
    (hx : x ∈ uIcc z.re w.re) (hy : y ∈ uIcc z.im w.im) :
    (x:ℂ) + y*I ∈ Rectangle z w := by
  simpa [Rectangle, Complex.mem_reProdIm] using And.intro hx hy

/-- The area integral is controlled by the defect on this rectangle
alone. Its sides need not be increasing. -/
theorem area_zero {z w : ℂ}
    (hlim : TendstoUniformlyOn F (fun _ => 0) l (Rectangle z w)) :
    Tendsto (fun n => ∫ x : ℝ in z.re..w.re, ∫ y : ℝ in z.im..w.im,
      F n (x + y*I)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let A := |w.im-z.im| * |w.re-z.re|
  have hA : 0 ≤ A := by unfold A; positivity
  have hu := Metric.tendstoUniformlyOn_iff.mp hlim (ε/(A+1)) (by positivity)
  filter_upwards [hu] with n hn
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ (scale hε hA)
  unfold A
  rw [← mul_assoc]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [dist_zero_left] using
    (hn _ (mem_rectangle (uIoc_subset_uIcc hx) (uIoc_subset_uIcc hy))).le

theorem rectangle [l.NeBot] {z w : ℂ}
    (hF : ∀ᶠ n in l, DifferentiableOn ℝ (F n) (Rectangle z w))
    (hD : ∀ᶠ n in l, ContinuousOn (dbar (F n)) (Rectangle z w))
    (hf : ContinuousOn f (Rectangle z w))
    (hlim : TendstoUniformlyOn F f l (Rectangle z w))
    (hzero : TendstoUniformlyOn (fun n => dbar (F n)) (fun _ => 0) l (Rectangle z w)) :
    Complex.wedgeIntegral z w f = - Complex.wedgeIntegral w z f := by
  have hK : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hc := hF.mono (fun _ hn => hn.continuousOn)
  have horiz (c : ℝ) (h : c ∈ uIcc z.im w.im) :=
    segment (a := z.re) (b := w.re) (g := fun x : ℝ => (x:ℂ) + c*I)
      (by fun_prop) (fun _ hx => mem_rectangle hx h) hc hf hlim
  have vert (c : ℝ) (h : c ∈ uIcc z.re w.re) :=
    segment (a := z.im) (b := w.im) (g := fun y : ℝ => (c:ℂ) + y*I)
      (by fun_prop) (fun _ hy => mem_rectangle h hy) hc hf hlim
  have ht := (((horiz _ left_mem_uIcc).sub (horiz _ right_mem_uIcc)).add
    ((vert _ right_mem_uIcc).const_smul I)).sub ((vert _ left_mem_uIcc).const_smul I)
  rw [← add_eq_zero_iff_eq_neg, Complex.wedgeIntegral_add_wedgeIntegral_eq]
  refine tendsto_nhds_unique ht ((area_zero hzero).congr' ?_)
  filter_upwards [hF, hD] with n hn hn'
  exact (Complex.integral_boundary_rect_of_differentiableOn_real (F n) z w
    hn (hn'.integrableOn_compact hK)).symm

/-- Morera, using convergence on compact subsets of an open chart.
The approximants need not be complex differentiable. -/
theorem differentiableOn_limit [CompleteSpace E] [l.NeBot] (hU : IsOpen U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℝ (F n) U)
    (hD : ∀ᶠ n in l, ContinuousOn (dbar (F n)) U)
    (hlim : ∀ K, K ⊆ U → IsCompact K → TendstoUniformlyOn F f l K)
    (hzero : ∀ K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n => dbar (F n)) (fun _ => 0) l K) :
    DifferentiableOn ℂ f U := by
  have hc := ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr hlim).continuousOn
    (hF.mono (fun _ hn => hn.continuousOn)).frequently
  refine (Complex.isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp
    ⟨fun z w hz => ?_, hc⟩
  have hK : IsCompact (Rectangle z w) := isCompact_uIcc.reProdIm isCompact_uIcc
  exact rectangle (hF.mono fun _ hn => hn.mono hz) (hD.mono fun _ hn => hn.mono hz)
    (hc.mono hz) (hlim _ hz hK) (hzero _ hz hK)

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
  {B : ℂ → E →L[ℂ] G} {z : ℂ}

private theorem applied_deriv (hB : DifferentiableAt ℝ B z) (hf : DifferentiableAt ℝ f z) :
    HasFDerivAt (fun x => B x (f x))
      (((B z).restrictScalars ℝ).comp (fderiv ℝ f z) +
        ((ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ).comp (fderiv ℝ B z)).flip (f z))
      z := by
  let R := ContinuousLinearMap.restrictScalarsL ℂ E G ℝ ℝ
  exact (R.hasFDerivAt.comp z hB.hasFDerivAt).clm_apply hf.hasFDerivAt

theorem dbar_apply (hB : DifferentiableAt ℝ B z) (hf : DifferentiableAt ℝ f z) :
    dbar (fun x => B x (f x)) z = dbar B z (f z) + B z (dbar f z) := by
  unfold dbar
  rw [(applied_deriv hB hf).fderiv]
  change I • (B z (fderiv ℝ f z 1) + (fderiv ℝ B z 1) (f z)) -
      (B z (fderiv ℝ f z I) + (fderiv ℝ B z I) (f z)) =
    (I • (fderiv ℝ B z 1) (f z) - (fderiv ℝ B z I) (f z)) +
      B z (I • fderiv ℝ f z 1 - fderiv ℝ f z I)
  rw [map_sub, map_smul, smul_add]
  abel

theorem uniform_apply {K : Set ℂ} (hK : IsCompact K) (hB : ContinuousOn B K)
    (hlim : TendstoUniformlyOn F f l K) :
    TendstoUniformlyOn (fun n x => B x (F n x)) (fun x => B x (f x)) l K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh := Metric.tendstoUniformlyOn_iff.mp hlim (ε/(|C|+1)) (by positivity)
  filter_upwards [hh] with n hn
  intro x hx
  have hb := (hC x hx).trans (le_abs_self _)
  have he := hn x hx
  rw [dist_eq_norm] at he
  rw [dist_eq_norm, ← map_sub]
  refine ((B x).le_opNorm _).trans_lt ?_
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul he.le hb (norm_nonneg _) (by positivity))
    (scale hε (abs_nonneg C))

/-- It suffices that the limiting defects cancel after a fixed smooth
change of frame, without differentiating the limiting section f. -/
theorem differentiableOn_apply_limit [CompleteSpace G] [l.NeBot] (hU : IsOpen U)
    (hB : DifferentiableOn ℝ B U) (hDB : ContinuousOn (dbar B) U)
    (hF : ∀ᶠ n in l, DifferentiableOn ℝ (F n) U)
    (hD : ∀ᶠ n in l, ContinuousOn (dbar (F n)) U)
    (hlim : ∀ K, K ⊆ U → IsCompact K → TendstoUniformlyOn F f l K)
    {g : ℂ → E} (hglim : ∀ K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n => dbar (F n)) g l K)
    (hcancel : ∀ x ∈ U, dbar B x (f x) + B x (g x) = 0) :
    DifferentiableOn ℂ (fun x => B x (f x)) U := by
  refine differentiableOn_limit (F := fun n x => B x (F n x)) (l := l) hU ?_ ?_ ?_ ?_
  · filter_upwards [hF] with n hn
    intro x hx
    exact (applied_deriv (hB.differentiableAt (hU.mem_nhds hx))
      (hn.differentiableAt (hU.mem_nhds hx))).differentiableAt.differentiableWithinAt
  · filter_upwards [hF,hD] with n hn hd
    apply ((hDB.clm_apply hn.continuousOn).add (hB.continuousOn.clm_apply hd)).congr
    intro x hx
    exact dbar_apply (hB.differentiableAt (hU.mem_nhds hx))
      (hn.differentiableAt (hU.mem_nhds hx))
  · exact fun K hKU hK => uniform_apply hK (hB.continuousOn.mono hKU) (hlim K hKU hK)
  · intro K hKU hK
    have h₁ := uniform_apply hK (hDB.mono hKU) (hlim K hKU hK)
    have h₂ := uniform_apply hK (hB.continuousOn.mono hKU) (hglim K hKU hK)
    apply ((h₁.add h₂).congr_right (g := fun _ => 0) (fun x hx => hcancel x (hKU hx))).congr
    filter_upwards [hF] with n hn
    intro x hx
    exact (dbar_apply (hB.differentiableAt (hU.mem_nhds (hKU hx)))
      (hn.differentiableAt (hU.mem_nhds (hKU hx)))).symm

theorem differentiableOn_frame [CompleteSpace G] [l.NeBot] (hU : IsOpen U)
    (hB : DifferentiableOn ℝ B U) (hDB : ContinuousOn (dbar B) U)
    {A : ℂ → E →L[ℂ] E} (hA : ∀ x ∈ U, dbar B x = (B x).comp (A x))
    (hF : ∀ᶠ n in l, DifferentiableOn ℝ (F n) U)
    (hD : ∀ᶠ n in l, ContinuousOn (dbar (F n)) U)
    (hlim : ∀ K, K ⊆ U → IsCompact K → TendstoUniformlyOn F f l K)
    (hglim : ∀ K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n => dbar (F n)) (fun x => -(A x (f x))) l K) :
    DifferentiableOn ℂ (fun x => B x (f x)) U := by
  apply differentiableOn_apply_limit hU hB hDB hF hD hlim hglim
  intro x hx
  simp [hA x hx]

theorem dbar_comp (L : E →L[ℂ] G) (hf : DifferentiableAt ℝ f z) :
    dbar (fun x => L (f x)) z = L (dbar f z) := by
  have h := (L.restrictScalars ℝ).hasFDerivAt.comp z hf.hasFDerivAt
  unfold dbar
  change I • fderiv ℝ (L.restrictScalars ℝ ∘ f) z 1 -
    fderiv ℝ (L.restrictScalars ℝ ∘ f) z I = _
  rw [h.fderiv, map_sub, map_smul]
  rfl

variable {J : Type*} [Fintype J]

theorem uniform_pi {K : Set ℂ} {v : ℂ → J → ℂ} {V : ι → ℂ → J → ℂ}
    (hv : ∀ i, TendstoUniformlyOn (fun n x => V n x i) (fun x => v x i) l K) :
    TendstoUniformlyOn V v l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := eventually_all.mpr (fun i => Metric.tendstoUniformlyOn_iff.mp (hv i) ε hε)
  filter_upwards [ht] with n hn
  intro x hx
  exact (dist_pi_lt_iff hε).mpr (fun i => hn i x hx)

theorem dbar_pi {v : ℂ → J → ℂ} (hv : DifferentiableAt ℝ v z) (i : J) :
    dbar (fun x => v x i) z = dbar v z i :=
  dbar_comp (ContinuousLinearMap.proj i) hv

open scoped Matrix.Norms.Elementwise Matrix
open Tangent (Mat)

abbrev Vec := Fin 2 → ℂ

def frameMap : Mat →L[ℂ] Vec →L[ℂ] Vec :=
  (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap

theorem frameMap_apply (A : Mat) (x : Vec) : frameMap A x = A *ᵥ x := by rfl

theorem dbar_mulVec {P : ℂ → Mat} {v : ℂ → Vec}
    (hP : DifferentiableAt ℝ P z) (hv : DifferentiableAt ℝ v z) :
    dbar (fun x => P x *ᵥ v x) z = dbar P z *ᵥ v z + P z *ᵥ dbar v z := by
  have hp : DifferentiableAt ℝ (fun x => frameMap (P x)) z :=
    (frameMap.restrictScalars ℝ).differentiableAt.comp z hP
  have he := dbar_apply hp hv
  erw [dbar_comp frameMap hP] at he
  exact he

variable {P A : ℂ → Mat} {v : ℂ → Vec} {V : ι → ℂ → Vec}

/-- Matrix version for an actual frame P and a column v. A includes the
factor 2i, so dbar P = P A and the limiting column defect is -A v. -/
theorem differentiableOn_mulVec [l.NeBot] (hU : IsOpen U)
    (hP : DifferentiableOn ℝ P U) (hDP : ContinuousOn (dbar P) U)
    (hA : ∀ x ∈ U, dbar P x = P x * A x)
    (hV : ∀ᶠ n in l, DifferentiableOn ℝ (V n) U)
    (hDV : ∀ᶠ n in l, ContinuousOn (dbar (V n)) U)
    (hlim : ∀ K, K ⊆ U → IsCompact K → TendstoUniformlyOn V v l K)
    (hglim : ∀ K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n => dbar (V n)) (fun x => -(A x *ᵥ v x)) l K) :
    DifferentiableOn ℂ (fun x => P x *ᵥ v x) U := by
  have hp : DifferentiableOn ℝ (fun x => frameMap (P x)) U :=
    (frameMap.restrictScalars ℝ).differentiable.comp_differentiableOn hP
  have hdp : ContinuousOn (dbar (fun x => frameMap (P x))) U :=
    (frameMap.continuous.comp_continuousOn hDP).congr
      (fun _ hx => dbar_comp frameMap (hP.differentiableAt (hU.mem_nhds hx)))
  refine differentiableOn_apply_limit hU hp hdp hV hDV hlim hglim ?_
  intro x hx
  erw [dbar_comp frameMap (hP.differentiableAt (hU.mem_nhds hx)), hA x hx,
    map_neg, frameMap_apply, frameMap_apply, Matrix.mulVec_mulVec, add_neg_cancel]

/-- Same conclusion from scalar inputs, for use with componentwise
regularizations of the Cauchy kernel. -/
theorem differentiableOn_mulVec_components [l.NeBot] (hU : IsOpen U)
    (hP : DifferentiableOn ℝ P U) (hDP : ContinuousOn (dbar P) U)
    (hA : ∀ x ∈ U, dbar P x = P x * A x)
    (hV : ∀ i, ∀ᶠ n in l, DifferentiableOn ℝ (fun x => V n x i) U)
    (hDV : ∀ i, ∀ᶠ n in l, ContinuousOn (dbar (fun x => V n x i)) U)
    (hlim : ∀ i K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n x => V n x i) (fun x => v x i) l K)
    (hglim : ∀ i K, K ⊆ U → IsCompact K →
      TendstoUniformlyOn (fun n => dbar (fun x => V n x i))
        (fun x => -(A x *ᵥ v x) i) l K) :
    DifferentiableOn ℂ (fun x => P x *ᵥ v x) U := by
  have hv : ∀ᶠ n in l, DifferentiableOn ℝ (V n) U :=
    (eventually_all.mpr hV).mono fun _ hn => differentiableOn_pi.mpr hn
  refine differentiableOn_mulVec hU hP hDP hA hv ?_ ?_ ?_
  · filter_upwards [hv, eventually_all.mpr hDV] with n hn hd
    refine continuousOn_pi.mpr (fun i => (hd i).congr ?_)
    exact fun x hx => (dbar_pi (hn.differentiableAt (hU.mem_nhds hx)) i).symm
  · exact fun K hKU hK => uniform_pi (fun i => hlim i K hKU hK)
  · intro K hKU hK
    apply uniform_pi
    intro i
    apply (hglim i K hKU hK).congr
    filter_upwards [hv] with n hn
    exact fun x hx => dbar_pi (hn.differentiableAt (hU.mem_nhds (hKU hx))) i

theorem dbar_of_holomorphic (hf : DifferentiableAt ℂ f z) : dbar f z = 0 := by
  unfold dbar
  rw [(hf.hasFDerivAt.restrictScalars ℝ).fderiv]
  change I • fderiv ℂ f z 1 - fderiv ℂ f z I = 0
  rw [← map_smul, smul_eq_mul, mul_one, sub_self]

/-- The reverse implication for a differentiable column in an injective
frame. This gives the input for the reverse direction of Frame (B2). -/
theorem dbar_of_frame (hP : DifferentiableAt ℝ P z)
    (hinj : Function.Injective (fun w => P z *ᵥ w))
    (hA : dbar P z = P z * A z)
    (hv : DifferentiableAt ℝ v z)
    (hsec : DifferentiableAt ℂ (fun x => P x *ᵥ v x) z) :
    dbar v z = -(A z *ᵥ v z) := by
  have he := dbar_of_holomorphic hsec
  rw [dbar_mulVec hP hv, hA, ← Matrix.mulVec_mulVec, add_comm] at he
  apply hinj
  change P z *ᵥ dbar v z = P z *ᵥ -(A z *ᵥ v z)
  rw [Matrix.mulVec_neg, ← add_eq_zero_iff_eq_neg]
  exact he

end CriticalAMO.MoreraLimit
