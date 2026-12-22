module

public import AA_OrientationWitness
public import AA_ChartHalfShift

/-! # The oriented half-gauge in real coordinates, without a sign ambiguity -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding RealUpper SmoothCylinder Recip
open Monodromy (Point Construction)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {p q q' : Point} {h k E : ℝ} {s t u H a : ℂ} {W A : ℂ → Mat} {X₀ U V : Mat}

theorem transposed_base (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :
    (base k)ᵀ * (raw e s k z)ᵀ = (realTransfer e s k z)ᵀ * (base k)ᵀ := by
  rw [← transpose_mul,← base_transfer,transpose_mul]

theorem signed_shift (ha : a ≠ 0)
    (ho : ∀ z : ℂ, A (z+1) * (a • (V * (base q.k)ᵀ)) =
      A z * (a • (V * (base q.k)ᵀ)) * (raw q.e q.s q.k (z/h))ᵀ) (x : ℝ) :
    A (↑(x+1) : ℂ) * V = A x*V*(Chart.matrix q (x/h))ᵀ := by
  have ht := ho x
  simp only [mul_smul_comm,smul_mul_assoc] at ht
  have ht' := smul_right_injective Mat ha ht
  rw [← mul_assoc,← mul_assoc (A x),mul_assoc _ (base q.k)ᵀ,transposed_base,← mul_assoc] at ht'
  have hu : IsUnit (base q.k)ᵀ.det := by rw [det_transpose]; exact base_unit _
  have hx := congrArg (fun B : Mat => B * ((base q.k)ᵀ)⁻¹) ht'
  rw [Complex.ofReal_add,Complex.ofReal_one,Chart.matrix,Complex.ofReal_div]
  simpa only [mul_assoc _ (base q.k)ᵀ,mul_nonsing_inv _ hu,mul_one] using hx

theorem gauge_factor (hk : k ≠ 0) (hs : ‖s‖ = 1) (hH : ‖H‖ = 1) (hu : ‖u‖ = 1)
    (hw : u*(I*k)*s/H^2 = (|k|:ℝ) * conj u) :
    ∃ K : Mat, ∀ x : ℝ, (base k)ᵀ * ChartTransition.L (I*k) (turn x) =
      (gauge k (path u x))ᵀ * K := by
  let T := ChartTransition.J H s (I*k) * Zᵀ
  have hu' := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have ht : IsUnit T.det := by
    have hs' := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
    have hH' := norm_ne_zero_iff.mp (hH.trans_ne one_ne_zero)
    unfold T
    rw [det_mul,det_transpose,ChartTransition.det_J,isUnit_iff_ne_zero]
    exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr hs') (pow_ne_zero _ hH'))
      (by simp [Z,det_fin_two])
  refine ⟨u⁻¹ • ((base (-k⁻¹))ᵀ * T⁻¹),fun x => ?_⟩
  have hx := congrArg Matrix.transpose (gauge_eq hk (path u x))
  rw [transpose_mul,transpose_mul,show wire k (path u x) =
      u • (Z * (ChartTransition.D H s (I*k) (turn x))ᵀ) from wire_eq hk (turn_unit x) hw,
    transpose_smul,transpose_mul,transpose_transpose,ChartTransition.D,
    mul_assoc (ChartTransition.L _ _)] at hx
  rw [mul_smul_comm,← mul_assoc,hx,mul_smul_comm,smul_mul_assoc,inv_smul_smul₀ hu']
  change _ = (base k)ᵀ * (ChartTransition.L _ _ * T) * T⁻¹
  rw [mul_assoc,mul_assoc,mul_nonsing_inv _ ht,mul_one]

theorem half_turn (x h : ℝ) : half h x = turn (x/h) := by
  rw [half,turn,Complex.ofReal_div]
  congr 1
  ring

theorem shift_turn (x h : ℝ) : half h (↑(x+1/2):ℂ) = turn ((x+1/2)/h) := half_turn _ _

def twisted (h : ℝ) (k : ℝ) (u : ℂ) (B : ℝ → Mat) (x : ℝ) :=
  B (x+1/2) * (gauge k (path u ((x+1/2)/h)))ᵀ

theorem twisted_shift (hk : q.k ≠ 0) (hs : q'.s = turn h⁻¹ / q.s) (ht : q'.k = -q.k⁻¹)
    (hw : u*(I*q.k)*q.s/(turn h⁻¹)^2 = (|q.k|:ℝ) * conj u)
    {B : ℝ → Mat} (hb : ∀ x, B (x+1) = B x * (Chart.matrix q (x/h))ᵀ) (x : ℝ) :
    twisted h q.k u B (x+1) = twisted h q.k u B x * (Chart.matrix q' (x/h))ᵀ := by
  have hsn : q'.s ≠ 0 := norm_ne_zero_iff.mp (q'.phase_unit.trans_ne one_ne_zero)
  have htn : (I*q'.k:ℂ) ≠ 0 := by simp [ht,hk]
  have he : (q'.e:ℂ) = ChartTransition.nextE (turn h⁻¹) q.s (I*q.k) := by
    rw [ChartTransition.next_energy,(ChartTransition.surface_iff hsn htn).mp q'.surface,hs,ht]
    simp [ChartTransition.energy,ChartTransition.nextS,ChartTransition.nextT,
      _root_.mul_inv_rev,div_eq_mul_inv]
    ring
  have hg := gauge_transfer hk q.phase_unit q.surface he hw ((x+1/2)/h)
  rw [← hs,← ht,show (x+1/2)/h + -(h⁻¹/2) = x/h by ring] at hg
  rw [twisted,twisted,add_right_comm x 1,hb,
    show (x+1/2+1)/h = (x+1/2)/h + h⁻¹ by ring,mul_assoc,mul_assoc,
    ← transpose_mul,← transpose_mul]
  exact congrArg (fun M : Mat => B (x+1/2)*Mᵀ) hg.symm

theorem negative_readout (hh : h ≠ 0) (hd : ∀ z, (A z).det = 1) (h₀ : A 0 = 1)
    {B : ℝ → Mat} (hr : IsReal (B 0)) (hb : (B 0).det.re < 0)
    (hs : ∀ x, B (x+1) = B x * (Chart.matrix q (x/h))ᵀ)
    (hk : ∀ x : ℝ, A x = B x * V) : read (samples h A) = params q := by
  have hv : V = (B 0)⁻¹ := by
    apply Eq.symm
    apply Matrix.inv_eq_right_inv
    rw [← hk,Complex.ofReal_zero,h₀]
  have hn : (B 0).det ≠ 0 := fun h => hb.ne (by rw [h,Complex.zero_re])
  have hr' : IsReal Vᵀ := by rw [hv]; exact fun i j => inv_real hr hn j i
  have hn' : Vᵀ.det.re < 0 := by
    rw [hv,det_transpose,det_nonsing_inv,Ring.inverse_eq_inv,Complex.inv_re]
    exact div_neg_of_neg_of_pos hb (Complex.normSq_pos.mpr hn)
  apply Aligned.readout (U:=Vᵀ)
  apply aligned_real hr' hn'
  intro x
  have he : A (↑(h*x) + 1 : ℂ) * (1:Mat) = B (h*x) * (Chart.matrix q x)ᵀ * V := by
    rw [mul_one,← Complex.ofReal_one,← Complex.ofReal_add,hk,hs,mul_div_cancel_left₀ x hh]
  rw [mul_one] at he
  have ha := congrArg (fun T : Mat => (A (h*x:ℝ))⁻¹*T) he
  have hu : V * ((A (h*x:ℝ))⁻¹ * A (↑(h*x) + 1 : ℂ)) = (Chart.matrix q x)ᵀ * V := by
    have hv' : V * (A (h*x:ℝ))⁻¹ * B (h*x) = 1 := by
      have hb' : IsUnit (B (h*x)).det := by
        have ht := hd (h*x:ℝ)
        rw [hk,det_mul] at ht
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (ht.trans_ne one_ne_zero))
      have hv₀ : IsUnit V.det := by
        rw [hv,det_nonsing_inv,Ring.inverse_eq_inv,isUnit_iff_ne_zero]
        exact inv_ne_zero hn
      rw [hk,Matrix.mul_inv_rev,← mul_assoc,mul_nonsing_inv _ hv₀,one_mul,nonsing_inv_mul _ hb']
    rw [ha]
    simp only [← mul_assoc,hv',one_mul]
  rw [right,← transpose_mul,hu,transpose_mul,transpose_transpose]

theorem base_zero (c : Construction h p.e p.s p.k) (hw : c.IsOrdinary W) : normFrame c W 0 = 1 :=
  mul_nonsing_inv _ (by simp [hw.lifted_det])

end CriticalAMO.Orientation
