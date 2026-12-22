module

public import AA_FrameTranslation
public import AA_FrameConnection
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # The anti-periodic frame from a single vanishing section

On the double cover τ² = T, the two columns are τu(T) and its backward
translate.  If H² = ρ, the unit shift acts on τ by multiplication by H.
The actual matrices in the smooth frame need not be holomorphic; the
holomorphic assertions concern their coordinates in local frames.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.FrameSection.Translation
open Filter Matrix
open Tangent (Mat)
open FrameWronskian (reflect reflect_ne)
open scoped Topology ComplexConjugate

variable {A : Atlas} {R : Reality A} {ρ H c z τ : ℂ} {u : ℂ → Vec} {S : Translation R ρ}

def back (S : Translation R ρ) (u : ℂ → Vec) (z : ℂ) : Vec :=
  (S.L (z/ρ))⁻¹ *ᵥ u (z/ρ)

def first (u : ℂ → Vec) (τ : ℂ) := τ • u (τ^2)

def second (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (τ : ℂ) :=
  (τ/H) • S.back u (τ^2)

theorem anti (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (τ : ℂ) :
    first u (-τ) = -first u τ ∧ S.second H u (-τ) = -S.second H u τ := by
  simp [first, second, neg_div]

structure Pair (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (c : ℂ) : Prop where
  sq : H^2 = ρ
  volume : Frame.VolumeFrame A
  regular : Regular A u
  nonzero : ∀ z, u z ≠ 0
  order : OrderAtInfinity u 1
  real : Symmetry R u 1
  residue : c ≠ 0
  wronskian : ∀ z, z ≠ 0 → S.W u z = c / z

theorem pair_dichotomy (S : Translation R ρ) (ha : Frame.SmoothAtlas A) (hH : H^2 = ρ) :
    Frame.Framed A ∨ ∃ u c, S.Pair H u c := by
  obtain ⟨p,hp⟩ := ha.exists_adapted
  rcases S.dichotomy ha.vol hp with h|h
  · exact .inl h
  · obtain ⟨u,c,hu,hun,ho,hr,hc,hw⟩ := h
    exact .inr ⟨u,c,hH,ha.vol,hu,hun,ho,hr,hc,hw⟩

theorem rot_ne (S : Translation R ρ) : ρ ≠ 0 :=
  norm_ne_zero_iff.mp (S.rotation.trans_ne one_ne_zero)

theorem map_back (S : Translation R ρ) (u : ℂ → Vec) (hz : z ≠ 0) :
    S.L (z/ρ) *ᵥ S.back u z = u (z/ρ) := by
  have hd := S.det _ (div_ne_zero hz S.rot_ne)
  rw [back, mulVec_mulVec, mul_nonsing_inv _ (by rw [hd]; exact isUnit_one), one_mulVec]

def coeff (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (z : ℂ) : ℂ :=
  H * wedge (u (z/ρ)) (S.shifted (S.shifted u) (z/ρ)) / S.W u (z/ρ)

private theorem scalar_wedge {x y w : Vec} (hn : wedge x y ≠ 0) (h : wedge y w = 0) :
    w = (wedge x w / wedge x y) • y := by
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hn]
  unfold wedge at *
  fin_cases i <;> simp
  · linear_combination -x 0 * h
  · linear_combination -x 1 * h

private theorem J_add (R : Reality A) (hz : z ≠ 0) (x y : Vec) :
    R.J z (x+y) = R.J z x + R.J z y := by
  obtain ⟨M,-,he⟩ := R.local_change z hz
  apply mulVec_injective_of_det_ne_zero (A.invert z).self_of_nhds
  simp only [mulVec_add, he.self_of_nhds, star_add]

namespace Pair
variable (p : S.Pair H u c)

include p

theorem unit : ‖H‖ = 1 := by
  have hh := congrArg norm p.sq
  rw [norm_pow, S.rotation] at hh
  nlinarith [norm_nonneg H]

theorem ne : H ≠ 0 := norm_ne_zero_iff.mp (p.unit.trans_ne one_ne_zero)

theorem det_back (hz : z ≠ 0) : wedge (u z) (S.back u z) = -c/(z/ρ) := by
  have ht := wedge_mul (S.L (z/ρ)) (u z) (S.back u z)
  rw [S.map_back u hz, S.det _ (div_ne_zero hz S.rot_ne), one_mul] at ht
  have hw := p.wronskian _ (div_ne_zero hz S.rot_ne)
  rw [W, shifted, mul_div_cancel₀ _ S.rot_ne] at hw
  rw [← ht, neg_div, ← hw]
  unfold wedge
  ring

/-- The determinant is −Hc because the second column is the backward,
not the forward, translate of the first. -/
theorem det (ht : τ ≠ 0) :
    wedge (first u τ) (S.second H u τ) = -H*c := by
  rw [first, second, wedge_smul, p.det_back (pow_ne_zero _ ht), ← p.sq]
  have hh := p.ne
  field_simp

theorem forward_second (ht : τ ≠ 0) :
    S.L (τ^2) *ᵥ S.second H u (H*τ) = first u τ := by
  have hz := mul_ne_zero p.ne ht
  have hrot : (H*τ)^2/ρ = τ^2 := by rw [mul_pow, p.sq, mul_div_cancel_left₀ _ S.rot_ne]
  have he := S.map_back u (pow_ne_zero 2 hz)
  rw [hrot] at he
  rw [second, mulVec_smul, he, mul_div_cancel_left₀ _ p.ne, first]

theorem back_real (hz : z ≠ 0) :
    R.J z (S.back u (reflect z)) = (z/ρ) • S.back u z := by
  have hz' := div_ne_zero hz S.rot_ne
  have ha : reflect (z/ρ) = reflect z / ρ := by
    apply (eq_div_iff S.rot_ne).mpr
    rw [mul_comm, reflect_rot S.rotation, mul_div_cancel₀ _ S.rot_ne]
  have he := S.commute _ hz' (S.back u (reflect z))
  rw [mul_div_cancel₀ _ S.rot_ne, ha, S.map_back u (reflect_ne hz), ← ha, p.real _ hz',
    pow_one] at he
  apply mulVec_injective_of_det_ne_zero ((S.det _ hz').trans_ne one_ne_zero)
  rw [← he, mulVec_smul, S.map_back u hz]

theorem real_columns (ht : τ ≠ 0) :
    R.J (τ^2) (first u (reflect τ)) = first u τ ∧
    R.J (τ^2) (S.second H u (reflect τ)) = S.second H u τ := by
  have hrt : reflect τ ^ 2 = reflect (τ^2) := by simp [reflect]
  have hct : conj (reflect τ) = τ⁻¹ := by simp [reflect]
  have hH : conj H * H = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p.unit]
    simp
  have ht₂ := pow_ne_zero 2 ht
  constructor
  · rw [first, first, hrt, R.anti _ ht₂, p.real _ ht₂, pow_one, smul_smul, hct]
    congr 1
    field_simp
  · rw [second, second, hrt, R.anti _ ht₂, p.back_real ht₂, smul_smul, map_div₀, hct]
    congr 1
    rw [← p.sq, show conj H = H⁻¹ from (inv_eq_of_mul_eq_one_left hH).symm]
    have hh := p.ne
    field_simp

theorem recurrence (hz : z ≠ 0) :
    H • S.shifted u z + H⁻¹ • S.back u z = S.coeff H u z • u z := by
  let w := H • S.shifted u z + H⁻¹ • S.back u z
  have hd : wedge (u z) w = 0 := by
    calc
      _ = H * S.W u z + H⁻¹ * wedge (u z) (S.back u z) := by
        simp [w, W, wedge]; ring
      _ = 0 := by
        rw [p.wronskian _ hz, p.det_back hz, ← p.sq]
        have hh := p.ne
        field_simp
        ring
  have he (x) : wedge (S.back u z) x = wedge (u (z/ρ)) (S.L (z/ρ) *ᵥ x) := by
    rw [← S.map_back u hz, wedge_mul, S.det _ (div_ne_zero hz S.rot_ne), one_mul]
  have hd' : wedge (S.back u z) (u z) = S.W u (z/ρ) := by
    rw [he, W, shifted, mul_div_cancel₀ _ S.rot_ne]
  have hm : wedge (S.back u z) w = H * wedge (u (z/ρ)) (S.shifted (S.shifted u) (z/ρ)) := by
    calc
      _ = H * wedge (S.back u z) (S.shifted u z) := by simp [w,wedge]; ring
      _ = _ := by rw [he]; simp [shifted, mul_div_cancel₀ _ S.rot_ne]
  have hne : wedge (S.back u z) (u z) ≠ 0 := by
    rw [hd', p.wronskian _ (div_ne_zero hz S.rot_ne)]
    exact div_ne_zero p.residue (div_ne_zero hz S.rot_ne)
  exact (scalar_wedge hne hd).trans (by rw [hd', hm, coeff])

theorem conj_H : conj H = H⁻¹ := by
  apply Eq.symm
  apply inv_eq_of_mul_eq_one_left
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, p.unit]
  simp

theorem coeff_real (hz : z ≠ 0) : conj (S.coeff H u (reflect z)) = S.coeff H u z := by
  have h₁ := congrArg (R.J z) (p.recurrence (reflect_ne hz))
  rw [J_add _ hz, R.anti _ hz, R.anti _ hz, R.anti _ hz,
    S.shifted_real p.real hz, p.back_real hz, p.real z hz, pow_one, pow_one,
    map_inv₀, p.conj_H, inv_inv, smul_smul, smul_smul, smul_smul] at h₁
  have hh := p.ne
  have h₂ := congrArg (fun x : Vec => z • x) (p.recurrence hz)
  simp only [smul_add, smul_smul] at h₂
  rw [show H⁻¹ * (ρ*z) = z * H by rw [← p.sq]; field_simp,
      show H * (z/ρ) = z * H⁻¹ by rw [← p.sq]; field_simp, h₂] at h₁
  apply mul_left_cancel₀ hz
  rw [mul_comm z (conj _)]
  exact (smul_left_injective ℂ (p.nonzero z) h₁).symm

theorem coeff_hol : FrameWronskian.Hol (S.coeff H u) := by
  have ha (z : ℂ) (hz : z ≠ 0) :
      AnalyticAt ℂ (fun w => A.B z w *ᵥ S.shifted (S.shifted u) w) z := by
    obtain ⟨M,hM,he⟩ := S.local_change z hz
    have hρ : AnalyticAt ℂ (fun w : ℂ => ρ*w) z := by fun_prop
    apply (hM.mulVec ((S.shifted_hol p.regular _ (mul_ne_zero S.rot_ne hz)).comp_of_eq
      hρ rfl)).congr
    filter_upwards [he] with w hw
    exact (hw _).symm
  have hn (z : ℂ) (hz : z ≠ 0) :
      DifferentiableAt ℂ (fun w => wedge (u w) (S.shifted (S.shifted u) w)) z := by
    have hx := differentiableAt_pi.mp (p.regular z).differentiableAt
    have hy := differentiableAt_pi.mp (ha z hz).differentiableAt
    apply (((hx 0).mul (hy 1)).sub ((hx 1).mul (hy 0))).congr_of_eventuallyEq
    filter_upwards [p.volume z] with w hw
    exact (show wedge (A.B z w *ᵥ u w) (A.B z w *ᵥ S.shifted (S.shifted u) w) =
      wedge (u w) (S.shifted (S.shifted u) w) by rw [wedge_mul,hw,one_mul]).symm
  intro z hz
  have hz' := div_ne_zero hz S.rot_ne
  have hw := (S.chart p.volume p.regular p.nonzero).hol _ hz'
  have hwn : S.W u (z/ρ) ≠ 0 := by
    rw [p.wronskian _ hz']
    exact div_ne_zero p.residue hz'
  have hd : DifferentiableAt ℂ (fun w => w/ρ) z := by fun_prop
  exact (((hn _ hz').const_mul H).div hw hwn).comp (f := fun w => w/ρ) z hd

theorem coord (i : Fin 2) : AnalyticAt ℂ (fun z => center A u z i) 0 :=
  ((ContinuousLinearMap.proj i : Vec →L[ℂ] ℂ).analyticAt _).fun_comp (p.regular 0)

theorem coords_ne : center A u 0 0 ≠ 0 ∧ center A u 0 1 ≠ 0 := by
  have hx := differentiableAt_pi.mp (p.regular 0).differentiableAt
  have hn : center A u 0 ≠ 0 := fun h => p.nonzero 0
    (mulVec_injective_of_det_ne_zero (A.invert 0).self_of_nhds (h.trans (mulVec_zero _).symm))
  have h₀ : center A u 0 0 ≠ 0 ∨ center A u 0 1 ≠ 0 := by
    by_contra! h
    exact hn (by ext i; fin_cases i <;> simp [h])
  have hw := FrameWronskian.wronskian (n := 1) le_rfl (S.chart p.volume p.regular p.nonzero)
    (S.upper p.volume u) (hx 0) (hx 1) h₀ (S.ratio_real p.nonzero p.real)
    (S.reflected p.real)
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul hw.2.1), right_ne_zero_of_mul hw.2.1⟩

omit p in
private theorem div_tendsto (hρ : ρ ≠ 0) :
    Tendsto (fun z : ℂ => z/ρ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun z : ℂ => z/ρ) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact div_ne_zero hz hρ

omit p in
theorem back_coords (S : Translation R ρ) (u : ℂ → Vec) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      center A (S.back u) z 0 = -(ρ/z) * center A u (z/ρ) 0 ∧
      center A (S.back u) z 1 = -(z/ρ) * center A u (z/ρ) 1 := by
  filter_upwards [(div_tendsto S.rot_ne).eventually S.top, self_mem_nhdsWithin]
    with z he hz
  have hz₀ : z ≠ 0 := hz
  have hρ := S.rot_ne
  have h := he (S.back u z)
  rw [S.map_back u hz₀, mul_div_cancel₀ _ hρ] at h
  have h₀ : center A u (z/ρ) 0 = -(z/ρ) * center A (S.back u) z 0 := by
    simpa [center, Matrix.mulVec, dotProduct, Fin.sum_univ_two, neg_div] using congrFun h 0
  have h₁ : center A u (z/ρ) 1 = (-1/(z/ρ)) * center A (S.back u) z 1 := by
    simpa [center, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h 1
  rw [h₀,h₁]
  constructor <;> field_simp

theorem coeff_upper :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), S.coeff H u z * center A u z 0 =
      -H*z * center A u (ρ*z) 0 - H/z * center A u (z/ρ) 0 := by
  filter_upwards [S.top, back_coords S u, self_mem_nhdsWithin] with z ht hb hz
  have ht' : center A (S.shifted u) z 0 = -z * center A u (ρ*z) 0 := by
    simpa [center, shifted, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      congrFun (ht (u (ρ*z))) 0
  have h := congrArg (A.B 0 z).mulVec (p.recurrence hz)
  rw [mulVec_add, mulVec_smul, mulVec_smul, mulVec_smul] at h
  have he : H * center A (S.shifted u) z 0 + H⁻¹ * center A (S.back u) z 0 =
      S.coeff H u z * center A u z 0 := congrFun h 0
  rw [← he, ht', hb.1, ← p.sq]
  have hh := p.ne
  have hz₀ : z ≠ 0 := hz
  field_simp
  ring

/-- Subtracting the two principal parts gives a real constant. The
removable quotient at zero uses the divided difference of x(z)−x(z/ρ),
where x is the first upper coordinate. -/
theorem harper : ∃ E : ℝ, ∀ z : ℂ, z ≠ 0 → S.coeff H u z = E - H/z - z/H := by
  let x := fun z => center A u z 0
  let q := fun z => x z - x (z/ρ)
  let f := fun z => S.coeff H u z + H/z + z/H
  let g := fun z => (-H*z*x (ρ*z) + H*dslope q 0 z)/x z + z/H
  have hx : AnalyticAt ℂ x 0 := p.coord 0
  have hx₀ : x 0 ≠ 0 := p.coords_ne.1
  have hm : AnalyticAt ℂ (fun z => x (ρ*z)) 0 :=
    hx.comp_of_eq (f := fun z => ρ*z) (by fun_prop) (mul_zero _)
  have hd : AnalyticAt ℂ (fun z => x (z/ρ)) 0 :=
    hx.comp_of_eq (f := fun z => z/ρ) (by fun_prop) (zero_div _)
  have hq : AnalyticAt ℂ q 0 := hx.sub hd
  have hg : DifferentiableAt ℂ g 0 := by
    have hn := (hq.dslope 0).differentiableAt
    have hu := hm.differentiableAt
    have hv := hx.differentiableAt
    have h₁ : DifferentiableAt ℂ (fun z => -H*z) 0 := by fun_prop
    have h₂ : DifferentiableAt ℂ (fun z => z/H) 0 := by fun_prop
    exact (((h₁.mul hu).add (hn.const_mul H)).div hv hx₀).add h₂
  have he : f =ᶠ[𝓝[≠] 0] g := by
    filter_upwards [p.coeff_upper, (hx.continuousAt.eventually_ne hx₀).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hc hn hz
    change S.coeff H u z * x z = -H*z*x (ρ*z)  - H/z*x (z/ρ) at hc
    unfold f g
    congr 1
    apply (eq_div_iff hn).mpr
    rw [add_mul, hc, dslope_of_ne _ (show z ≠ 0 from hz), slope_def_field]
    simp only [q, zero_div, sub_self, sub_zero]
    ring
  have hf : FrameWronskian.Hol f := by
    intro z hz
    have hc := p.coeff_hol z hz
    unfold f
    fun_prop
  have hr (z : ℂ) (hz : z ≠ 0) : conj (f (reflect z)) = f z := by
    simp only [f, map_add, map_div₀, p.coeff_real hz, p.conj_H]
    simp [reflect, div_eq_mul_inv]
    ring
  have h₀ := FrameWronskian.reflected_const hf hg he (fun z hz => by
    rw [← hr z (norm_pos_iff.mp (zero_lt_one.trans_le hz)), Complex.norm_conj])
  have hc : conj (g 0) = g 0 := by
    rw [← h₀ 1 one_ne_zero]
    simpa [reflect] using hr 1 one_ne_zero
  obtain ⟨E,hE⟩ := Complex.conj_eq_iff_real.mp hc
  refine ⟨E,fun z hz => ?_⟩
  rw [← hE, ← h₀ z hz]
  unfold f
  ring

theorem forward_first (ht : τ ≠ 0) :
    S.L (τ^2) *ᵥ first u (H*τ) = S.coeff H u (τ^2) • first u τ - S.second H u τ := by
  have he := congrArg (fun y : Vec => τ • y) (p.recurrence (pow_ne_zero 2 ht))
  simp only [smul_add, smul_smul] at he
  rw [first, first, second, mulVec_smul, mul_pow, p.sq, smul_smul, mul_comm H,
    mul_comm (S.coeff H u _), div_eq_mul_inv]
  exact eq_sub_of_add_eq he

end Pair

def columns (x y : Vec) : Mat := !![x 0, y 0; x 1, y 1]

def antiFrame (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (τ : ℂ) : Mat :=
  columns (first u τ) (S.second H u τ)

def harperMatrix (E : ℝ) (H z : ℂ) : Mat :=
  !![(E : ℂ) - H/z - z/H, 1; -1, 0]

private theorem columns_map (M : Mat) (x y : Vec) :
    M * columns x y = columns (M *ᵥ x) (M *ᵥ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem antiFrame_neg (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (τ : ℂ) :
    S.antiFrame H u (-τ) = - S.antiFrame H u τ := by
  obtain ⟨hx,hy⟩ := S.anti H u τ
  rw [antiFrame, antiFrame, hx, hy]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [columns]

namespace Pair
variable (p : S.Pair H u c)
include p

theorem antiFrame_det (ht : τ ≠ 0) : (S.antiFrame H u τ).det = -H*c := by
  simpa [antiFrame, columns, det_fin_two, wedge, mul_comm] using p.det ht

/-- The right multiplier is the transpose of the real-phase Harper matrix. -/
theorem monodromy : ∃ E : ℝ, ∀ τ : ℂ, τ ≠ 0 →
    S.L (τ^2) * S.antiFrame H u (H*τ) = S.antiFrame H u τ * harperMatrix E H (τ^2) := by
  obtain ⟨E,hE⟩ := p.harper
  refine ⟨E, fun τ ht => ?_⟩
  rw [antiFrame, antiFrame, columns_map, p.forward_first ht, p.forward_second ht,
    hE _ (pow_ne_zero 2 ht)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, harperMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- In each finite punctured chart, removing the common factor τ from
both columns leaves holomorphic sections in T = τ². -/
theorem local_hol (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w => A.B z w *ᵥ u w) z ∧
    AnalyticAt ℂ (fun w => A.B z w *ᵥ (H⁻¹ • S.back u w)) z := by
  have hc : AnalyticAt ℂ (S.coeff H u) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      ((continuousAt_id.eventually_ne hz).mono fun w hw => p.coeff_hol w hw)
  have hH : AnalyticAt ℂ (fun _ : ℂ => H) z := analyticAt_const
  refine ⟨p.regular z, ?_⟩
  apply ((hc.smul (p.regular z)).sub (hH.smul (S.shifted_hol p.regular z hz))).congr
  filter_upwards [continuousAt_id.eventually_ne hz] with w hw
  have he := (eq_sub_of_add_eq' (p.recurrence (show w ≠ 0 from hw)))
  rw [he, mulVec_sub, mulVec_smul, mulVec_smul]
  rfl

end Pair

/-- In the chart of (U43) the inverse change from the old coordinates
is diag(τ, τ⁻¹). -/
def topChart (A : Atlas) (z τ : ℂ) (x : Vec) : Vec :=
  ![τ * (A.B 0 z *ᵥ x) 0, τ⁻¹ * (A.B 0 z *ᵥ x) 1]

/-- At the other end use the reflected chart, with w = 1/T and τ² = w. -/
def bottomChart (R : Reality A) (w τ : ℂ) (x : Vec) : Vec :=
  star (topChart A (conj w) (conj τ) (R.J (conj w) x))

def EndRegular (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec)
    (branch : ℂ → ℂ) (chart : ℂ → ℂ → Vec → Vec) : Prop :=
  ∃ F, MatrixGerm F 0 ∧ (F 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ τ : ℂ, τ^2 = w →
      columns (chart w τ (first u (branch τ)))
        (chart w τ (S.second H u (branch τ))) = F w

namespace Pair
variable (p : S.Pair H u c)
include p

theorem top_regular : S.EndRegular H u id (topChart A) := by
  let x := fun z => center A u z 0
  let y := fun z => center A u z 1
  let F := fun z => (!![z * x z, -H * x (z/ρ); y z, (-z/(H*ρ)) * y (z/ρ)] : Mat)
  have hx : AnalyticAt ℂ x 0 := p.coord 0
  have hy : AnalyticAt ℂ y 0 := p.coord 1
  have hx' : AnalyticAt ℂ (fun z => x (z/ρ)) 0 :=
    hx.comp_of_eq (f := fun z => z/ρ) (by fun_prop) (zero_div _)
  have hy' : AnalyticAt ℂ (fun z => y (z/ρ)) 0 :=
    hy.comp_of_eq (f := fun z => z/ρ) (by fun_prop) (zero_div _)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [F, -neg_mul]
    · exact analyticAt_id.mul hx
    · exact (show AnalyticAt ℂ (fun _ : ℂ => -H) 0 from analyticAt_const).mul hx'
    · exact hy
    · exact (show AnalyticAt ℂ (fun w : ℂ => -w/(H*ρ)) 0 by fun_prop).mul hy'
  · simp [F, det_fin_two, x, y, p.ne, p.coords_ne]
  · filter_upwards [back_coords S u, self_mem_nhdsWithin] with z hb hz τ ht
    subst z
    have ht₀ : τ ≠ 0 := by
      intro h
      exact (show τ^2 ≠ 0 from hz) (by simp [h])
    have hH := p.ne
    have hρ := S.rot_ne
    unfold center at hb
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [columns, F, topChart, first, second, x, y, center, mulVec_smul,
        hb.1, hb.2, ht₀]
    all_goals field_simp
    rw [p.sq]

theorem bottom_regular : S.EndRegular H u Inv.inv (bottomChart R) := by
  obtain ⟨F,hF,hF₀,he⟩ := p.top_regular
  let G := fun w => Matrix.of fun i j => conj (F (conj w) i j)
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i j
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have hc : Tendsto (conj : ℂ → ℂ) (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_conj.tendsto 0
    filter_upwards [hc.eventually (hF i j).eventually_analyticAt] with w hw
    exact differentiableAt_conj_conj_iff.mpr hw.differentiableAt
  · rw [show (G 0).det = conj (F 0).det by simp [G,det_fin_two]]
    simpa using hF₀
  · have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (Complex.continuous_conj.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        simpa using hz
    filter_upwards [hc.eventually he, self_mem_nhdsWithin] with w hw hn τ ht
    have ht₀ : conj τ ≠ 0 := by
      have h : τ ≠ 0 := by
        intro hh
        exact (show w ≠ 0 from hn) (ht.symm.trans (by simp [hh]))
      simpa using h
    have ht' : conj τ ^ 2 = conj w := by rw [← map_pow, ht]
    have hx := p.real_columns ht₀
    rw [ht', show reflect (conj τ) = τ⁻¹ by simp [reflect]] at hx
    simp only [bottomChart, hx.1, hx.2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [G, ← hw _ ht', columns]

end Pair

/-- All claims in the anti-periodic alternative refer to the same two
columns and the same H, including the reflected extension at infinity. -/
structure AntiFramed (S : Translation R ρ) (H : ℂ) (u : ℂ → Vec) (E : ℝ) (D : ℂ) : Prop where
  det_ne : D ≠ 0
  det : ∀ τ, τ ≠ 0 → (S.antiFrame H u τ).det = D
  anti : ∀ τ, S.antiFrame H u (-τ) = -S.antiFrame H u τ
  real : ∀ τ, τ ≠ 0 → R.J (τ^2) (first u (reflect τ)) = first u τ ∧
    R.J (τ^2) (S.second H u (reflect τ)) = S.second H u τ
  local_hol : ∀ z, z ≠ 0 → AnalyticAt ℂ (fun w => A.B z w *ᵥ u w) z ∧
    AnalyticAt ℂ (fun w => A.B z w *ᵥ (H⁻¹ • S.back u w)) z
  top : S.EndRegular H u id (topChart A)
  bottom : S.EndRegular H u Inv.inv (bottomChart R)
  monodromy : ∀ τ, τ ≠ 0 →
    S.L (τ^2) * S.antiFrame H u (H*τ) = S.antiFrame H u τ * harperMatrix E H (τ^2)

/-- With a smooth atlas and a compatible translation, at least one
of the original and complementary charts has a holomorphic frame. -/
theorem smooth_alternative (S : Translation R ρ) (ha : Frame.SmoothAtlas A) (hH : H^2 = ρ) :
    Frame.Framed A ∨ ∃ u E D, S.AntiFramed H u E D := by
  rcases S.pair_dichotomy ha hH with h|⟨u,c,p⟩
  · exact .inl h
  obtain ⟨E,hE⟩ := p.monodromy
  exact .inr ⟨u,E,-H*c,mul_ne_zero (neg_ne_zero.mpr p.ne) p.residue,
    fun _ => p.antiFrame_det, S.antiFrame_neg H u, fun _ => p.real_columns,
    fun _ => p.local_hol, p.top_regular, p.bottom_regular, hE⟩

end CriticalAMO.FrameSection.Translation
