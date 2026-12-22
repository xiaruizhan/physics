module

public import AA_OrientationCentral

/-! # Canonical signed basis behind the oriented ordinary readout -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding RealUpper SmoothCylinder
open Monodromy (Point Construction)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {p q : Point} {h E : ℝ} {s t : ℂ} {W A : ℂ → Mat} {X₀ U : Mat}

theorem norm_det (c : Construction h p.e p.s p.k) (hw : c.IsOrdinary W) (z : ℂ) :
    (normFrame c W z).det = 1 := by
  simp [normFrame,det_nonsing_inv,hw.lifted_det]

theorem norm_real (c : Construction h p.e p.s p.k) (hw : c.IsOrdinary W) (x : ℝ) :
    IsReal (normFrame c W x) := by
  have hf (y : ℝ) : IsReal (c.D.F.lift W y) := IsReal.of_map
    (by simpa only [Complex.conj_ofReal] using
      hw.lifted_real c.N (Monodromy.OrdinaryRigidity.framed hw) y)
  exact (hf x).mul (inv_real (by simpa only [Complex.ofReal_zero] using hf 0)
    (by simp [hw.lifted_det]))

theorem aligned_real (hr : IsReal U) (hn : U.det.re < 0)
    (ho : ∀ x : ℝ, right A (h*x:ℝ) * U = U * Chart.matrix q x) :
    Aligned (samples h A) q U := by
  refine ⟨hr,hn,?_,?_,?_⟩
  · simpa [samples] using ho 0
  · simpa only [samples,Complex.ofReal_div,Complex.ofReal_ofNat,
      show h*(1/2) = (h/2:ℝ) by ring] using ho (1/2)
  · simpa only [samples,Complex.ofReal_div,Complex.ofReal_ofNat,
      show h*(1/4) = (h/4:ℝ) by ring] using ho (1/4)

theorem signed_normalizer (hh : h ≠ 0) (ha : ∀ x : ℝ, IsReal (A x)) (hd : ∀ z, (A z).det = 1)
    (hn : U.det ≠ 0) (he : read (samples h A) = params q)
    (ho : ∀ z : ℂ, A (z+1)*U = A z*U*(raw q.e q.s q.k (z/h))ᵀ) :
    ∃ (a : ℂ) (V : Mat), a ≠ 0 ∧ IsReal V ∧ V.det.re < 0 ∧ U = a • (V * (base q.k)ᵀ) := by
  let T := (Uᵀ)⁻¹ * base q.k
  have ht : T.det ≠ 0 := by
    unfold T
    rw [det_mul,det_nonsing_inv,Ring.inverse_eq_inv,det_transpose]
    exact mul_ne_zero (inv_ne_zero hn) (base_unit _).ne_zero
  let M := fun x : ℝ => right A (h*x:ℝ)
  have hm (x : ℝ) : IsReal (M x) := by
    have hr := (inv_real (ha (h*x)) (by simp [hd])).mul (ha (h*x+1))
    rw [Complex.ofReal_add,Complex.ofReal_one] at hr
    exact fun i j => hr j i
  have hi (x : ℝ) : M x * T = T * Chart.matrix q x := by
    simpa only [mul_div_cancel_left₀ x hh] using raw_right hd hn ho (h*x)
  obtain ⟨q',V,-,-,hr,hv,hv'⟩ := negative_basis ht hm hi
  have hv₀ := aligned_real (A:=A) (h:=h) hr hv hv'
  obtain rfl := read_unique he hv₀
  obtain ⟨a,rfl⟩ := proportional ht hi hv'
  have hi' : IsUnit (a • T)ᵀ.det := by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hv₀.ne
  have hi'' : IsUnit Uᵀ.det := by rwa [det_transpose,isUnit_iff_ne_zero]
  have h₁ : a ≠ 0 := by
    intro ha
    subst a
    exact hv₀.ne (by simp)
  have h₂ : (((a • T)ᵀ)⁻¹).det.re < 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv,det_transpose,Complex.inv_re]
    exact div_neg_of_neg_of_pos hv (Complex.normSq_pos.mpr hv₀.ne)
  refine ⟨a,((a • T)ᵀ)⁻¹,h₁,inv_real (fun i j => hr j i) hi'.ne_zero,h₂,?_⟩
  have hx : (a • T)ᵀ * U = a • (base q.k)ᵀ := by
    have h₀ : Uᵀ * T = base q.k := by
      unfold T
      rw [← mul_assoc,mul_nonsing_inv _ hi'',one_mul]
    rw [transpose_smul,smul_mul_assoc,← h₀,transpose_mul Uᵀ T,transpose_transpose]
  have hy := congrArg (fun B : Mat => ((a • T)ᵀ)⁻¹ * B) hx
  simpa only [← mul_assoc,nonsing_inv_mul _ hi',one_mul,mul_smul_comm] using hy

open ChartTransition (inBasis L)

theorem ZL (t τ : ℂ) : Recip.Z * L (-t) τ = -L t τ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Recip.Z,L,Matrix.mul_apply,Fin.sum_univ_two]

theorem Zright (E s t ξ : ℂ) :
    (CriticalAMO.Frame.transfer E s t ξ)ᵀ * Recip.Z =
      Recip.Z * (CriticalAMO.Frame.transfer E (-s) (-t) ξ)ᵀ := by
  have ht := congrArg Matrix.transpose (Recip.transfer_neg E (-s) (-t) ξ).symm
  have hz : Recip.Zᵀ = Recip.Z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Recip.Z]
  rwa [transpose_mul,transpose_mul,hz,neg_neg,neg_neg] at ht

theorem signed_basis (c : Construction h p.e p.s p.k) (hw : c.IsOrdinary W)
    (std : ChartTransition.Standard c.D.F W E s t X₀)
    (a : Oriented h (normFrame c W) p q s t E) :
    ∃ (Y K : Mat), Y.det ≠ 0 ∧
      (∀ z : ℂ, normFrame c W (z+1)*Y =
        normFrame c W z*Y*(raw q.e q.s q.k (z/h))ᵀ) ∧
      (∀ z τ : ℂ, inBasis c.D.F W X₀ z * L t τ =
        normFrame c W z * Y * L (I*q.k) τ * K) := by
  let Y := c.D.F.lift W 0 * X₀
  have ht : t = I * t.im := by apply Complex.ext <;> simp [std.imaginary]
  let q₀ : Point := ⟨E,s,t.im,std.unit,by unfold Surface; rw [← ht]; exact std.relation⟩
  have hu (z : ℂ) : normFrame c W z * Y = inBasis c.D.F W X₀ z := by
    unfold normFrame Y inBasis
    rw [← mul_assoc,mul_assoc _ _ (c.D.F.lift W 0),nonsing_inv_mul _ (by simp [hw.lifted_det]),
      mul_one]
  have hy : Y.det ≠ 0 := by unfold Y; rw [det_mul,hw.lifted_det,one_mul]; exact std.inv
  have hb : Monodromy.Exterior.coord q = Monodromy.Exterior.coord q₀ := by
    refine Prod.ext ?_ a.energy
    change q.s * (I*q.k) = s * (I*t.im)
    rw [← ht,a.parameter]
  rcases Winding.Decode.coord_eq_iff.mp hb with he|he
  · refine ⟨Y,1,hy,fun z => ?_,fun z τ => ?_⟩
    · rw [hu,hu,std.output,he]
      simp only [q₀,raw,← ht]
      rfl
    rw [mul_one,hu,he]
    simp only [q₀,← ht]
  · refine ⟨Y*Recip.Z,-1,by rw [det_mul]; exact mul_ne_zero hy (by simp [Recip.Z,det_fin_two]),
        fun z => ?_,fun z τ => ?_⟩
    · rw [← mul_assoc,← mul_assoc (normFrame c W z),hu,hu,std.output,mul_assoc,Zright,
        ← mul_assoc,he]
      simp only [Winding.Decode.flip,q₀,raw,Complex.ofReal_neg,mul_neg,← ht]
      rfl
    rw [← mul_assoc (normFrame c W z),hu,mul_assoc _ Recip.Z,mul_neg_one,he]
    simp only [Winding.Decode.flip,q₀,Complex.ofReal_neg,mul_neg,← ht,ZL,mul_neg,neg_neg]

end CriticalAMO.Orientation
