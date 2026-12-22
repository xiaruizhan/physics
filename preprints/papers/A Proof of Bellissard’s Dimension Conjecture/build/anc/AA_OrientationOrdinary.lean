module

public import AA_OrientationRead
public import AA_OrientationBasis

/-! # The true ordinary output has a continuous, signed representative (W5) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding RealUpper SmoothCylinder
open Monodromy (Point Construction)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {p q : Point} {h E : ℝ} {s t : ℂ} {W A : ℂ → Mat} {X₀ U : Mat}

theorem real_frame (ha : ∀ x : ℝ, IsReal (A x)) (hd : ∀ z, (A z).det = 1)
    (hc : Continuous A)
    (hl : ∀ x : ℝ, A (↑(x+h) : ℂ) = Chart.matrix p x * A x)
    (hu : IsReal U) (hn : U.det.re < 0)
    (hr : ∀ x : ℝ, right A x * U = U * Chart.matrix q (x/h)) :
    ∃ B : ℝ → Mat, Winding.Frame h 0 (Chart.loop p) (Chart.loop q) B ∧ (B 0).det.re < 0 := by
  have hu' : U.det ≠ 0 := fun h => hn.ne (by rw [h,Complex.zero_re])
  have ht : Uᵀ.det ≠ 0 := by rwa [det_transpose]
  have hi := inv_real (U:=Uᵀ) (fun i j => hu j i) ht
  have hn' : ((Uᵀ)⁻¹).det.re < 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv,det_transpose,Complex.inv_re]
    exact div_neg_of_neg_of_pos hn (Complex.normSq_pos.mpr hu')
  have hv : ((Uᵀ)⁻¹).det ≠ 0 := fun h => hn'.ne (by rw [h,Complex.zero_re])
  refine ⟨fun x => A x * (Uᵀ)⁻¹,
    ⟨(hc.comp Complex.continuous_ofReal).mul continuous_const,fun x => (ha x).mul hi,
      fun x => ?_,fun x => ?_,fun x => ?_⟩,?_⟩
  · rw [det_mul,hd,one_mul]
    exact hv
  · left
    rw [hl,mul_assoc,Chart.loop_A]
  · left
    have hr' := Monodromy.intertwine_right hu' (hr x)
    rw [right,transpose_transpose] at hr'
    have hs := congrArg (fun T : Mat => A x * T) hr'
    simp only [← mul_assoc,mul_nonsing_inv _ (show IsUnit (A x).det by simp [hd]),one_mul] at hs
    rwa [Complex.ofReal_add,Complex.ofReal_one,add_zero,Chart.loop_A]
  · rw [det_mul,hd,one_mul]
    exact hn'

theorem raw_right (hd : ∀ z, (A z).det = 1) (hn : U.det ≠ 0)
    (ho : ∀ z : ℂ, A (z+1) * U = A z * U * (raw q.e q.s q.k (z/h))ᵀ) (x : ℝ) :
    right A x * ((Uᵀ)⁻¹ * base q.k) =
      ((Uᵀ)⁻¹ * base q.k) * Chart.matrix q (x/h) := by
  have ht : IsUnit Uᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hn
  have he := congrArg (fun T : Mat => (A x)⁻¹ * T) (ho x)
  simp only [← mul_assoc,nonsing_inv_mul _ (show IsUnit (A x).det by simp [hd]),one_mul] at he
  have he' := congrArg Matrix.transpose he
  rw [transpose_mul,transpose_mul U,transpose_transpose] at he'
  have hh := congrArg (fun T : Mat => (Uᵀ)⁻¹ * T * (Uᵀ)⁻¹) he'
  simp only [← mul_assoc,nonsing_inv_mul _ ht,one_mul] at hh
  rw [mul_assoc _ Uᵀ,mul_nonsing_inv _ ht,mul_one] at hh
  rw [right,← mul_assoc,hh,mul_assoc,Chart.matrix,Complex.ofReal_div,mul_assoc _ (base _),
    base_transfer]

theorem ordinary (c : Construction h p.e p.s p.k) (hh : h ≠ 0) (hw : c.IsOrdinary W)
    (std : ChartTransition.Standard c.D.F W E s t X₀) :
    ∃ q : Point, Oriented h (normFrame c W) p q s t E := by
  let A := normFrame c W
  let Y := c.D.F.lift W 0 * X₀
  have ht : t = I * t.im := by apply Complex.ext <;> simp [std.imaginary]
  let q : Point :=
    ⟨E,s,t.im,std.unit,by unfold Surface; rw [← ht]; exact std.relation⟩
  have hu (z : ℂ) : A z * Y = ChartTransition.inBasis c.D.F W X₀ z := by
    unfold A normFrame Y ChartTransition.inBasis
    rw [← mul_assoc,mul_assoc _ _ (c.D.F.lift W 0),nonsing_inv_mul _ (by simp [hw.lifted_det]),
      mul_one]
  have hd (z : ℂ) : (A z).det = 1 := by
    simp [A,normFrame,det_nonsing_inv,hw.lifted_det]
  have hm (x : ℝ) : IsReal (A x) := by
    have hf (y : ℝ) : IsReal (c.D.F.lift W y) := IsReal.of_map
      (by simpa only [Complex.conj_ofReal] using
        hw.lifted_real c.N (Monodromy.OrdinaryRigidity.framed hw) y)
    exact (hf x).mul (inv_real (by simpa only [Complex.ofReal_zero] using hf 0)
      (by simp [hw.lifted_det]))
  have hc : Continuous A :=
    (hw.lifted_entire c.N).continuous.mul continuous_const
  have hl (x : ℝ) : A (↑(x+h) : ℂ) = Chart.matrix p x * A x := by
    simp only [A,normFrame,Complex.ofReal_add,SmoothCylinder.Frame.Ordinary.lifted_shift c.N,mul_assoc,
      Chart.matrix]
  have hy : Y.det ≠ 0 := by unfold Y; rw [det_mul,hw.lifted_det,one_mul]; exact std.inv
  have ho (z : ℂ) : A (z+1)*Y = A z*Y*(raw q.e q.s q.k (z/h))ᵀ := by
    rw [hu,hu,std.output]
    simp only [q,raw,← ht]
    rfl
  have hv : ((Yᵀ)⁻¹ * base q.k).det ≠ 0 := by
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,det_transpose]
    exact mul_ne_zero (inv_ne_zero hy) (base_unit _).ne_zero
  have hm' (x : ℝ) : IsReal (right A x) := by
    have hr := (inv_real (hm x) (by simp [hd])).mul (hm (x+1))
    rw [Complex.ofReal_add,Complex.ofReal_one] at hr
    exact fun i j => hr j i
  obtain ⟨q',V,he,hb,hr,hn,ho'⟩ :=
    negative_basis (M:=fun x => right A (h*x:ℝ)) hv (fun x => hm' _) (q:=q)
      (fun x => by simpa only [mul_div_cancel_left₀ x hh] using raw_right hd hy ho (h*x))
  have ha : Aligned (samples h A) q' V := by
    refine ⟨hr,hn,?_,?_,?_⟩
    · simpa [samples] using ho' 0
    · simpa only [samples,Complex.ofReal_div,Complex.ofReal_ofNat,
        show h*(1/2) = (h/2:ℝ) by ring] using ho' (1/2)
    · simpa only [samples,Complex.ofReal_div,Complex.ofReal_ofNat,
        show h*(1/4) = (h/4:ℝ) by ring] using ho' (1/4)
  exact ⟨q',he,hb.trans (by change s * (I*t.im) = s*t; rw [← ht]),ha.readout,ha.smooth,real_frame hm hd hc hl hr hn
    (fun x => by simpa only [mul_div_cancel₀ x hh] using ho' (x/h))⟩

end CriticalAMO.Orientation
