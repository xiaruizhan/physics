module

public import AA_FrameSection
public import AA_GaussianEnd
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

/-! # A smooth unimodular frame on the middle cylinder (Frame §1)

The initial path is a product of at most four unipotent shears.  A smooth
cutoff keeps both ends of a fundamental strip constant in their own frame.
Integer translation then gives a smooth frame on the universal cover.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder
open Matrix Filter Set
open Tangent (Mat)
open scoped Topology ContDiff Matrix.Norms.Elementwise

section Matrix
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F G : X → Mat}

theorem smooth_iff : ContDiff ℝ ∞ F ↔ ∀ i j, ContDiff ℝ ∞ (fun x => F x i j) := by
  exact contDiff_pi.trans (forall_congr' fun i => contDiff_pi)

theorem smooth_mul (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun x => F x * G x) := by
  apply smooth_iff.mpr
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((smooth_iff.mp hF i 0).mul (smooth_iff.mp hG 0 j)).add
    ((smooth_iff.mp hF i 1).mul (smooth_iff.mp hG 1 j))

theorem smoothAt_iff {x : X} :
    ContDiffAt ℝ ∞ F x ↔ ∀ i j, ContDiffAt ℝ ∞ (fun y => F y i j) x :=
  contDiffAt_pi.trans (forall_congr' fun _ => contDiffAt_pi)

theorem smoothAt_mul {x : X} (hF : ContDiffAt ℝ ∞ F x) (hG : ContDiffAt ℝ ∞ G x) :
    ContDiffAt ℝ ∞ (fun y => F y * G y) x := by
  apply smoothAt_iff.mpr
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((smoothAt_iff.mp hF i 0).mul (smoothAt_iff.mp hG 0 j)).add
    ((smoothAt_iff.mp hF i 1).mul (smoothAt_iff.mp hG 1 j))

theorem smooth_inv (hF : ContDiff ℝ ∞ F) (hd : ∀ x, (F x).det = 1) :
    ContDiff ℝ ∞ (fun x => (F x)⁻¹) := by
  have h := smooth_iff.mp hF
  apply smooth_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def,hd,adjugate_fin_two]
  exacts [h 1 1, (h 0 1).neg, (h 1 0).neg, h 0 0]

end Matrix

def upper (b : ℂ) : Mat := !![1,b;0,1]
def lower (c : ℂ) : Mat := !![1,0;c,1]

@[simp] theorem det_upper (b : ℂ) : (upper b).det = 1 := by simp [upper, det_fin_two]
@[simp] theorem det_lower (c : ℂ) : (lower c).det = 1 := by simp [lower, det_fin_two]
@[simp] theorem upper_zero : upper 0 = 1 := one_fin_two.symm
@[simp] theorem lower_zero : lower 0 = 1 := one_fin_two.symm

theorem smooth_upper : ContDiff ℝ ∞ upper := by
  apply smooth_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upper] <;> fun_prop

theorem smooth_lower : ContDiff ℝ ∞ lower := by
  apply smooth_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [lower] <;> fun_prop

theorem factor_three (A : Mat) (hd : A.det = 1) (hc : A 1 0 ≠ 0) :
    upper ((A 0 0 - 1) / A 1 0) * lower (A 1 0) * upper ((A 1 1 - 1) / A 1 0) = A := by
  rw [det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upper,lower, Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp
  all_goals first | ring1 | linear_combination hd

theorem factor_four (A : Mat) (hd : A.det = 1) :
    ∃ a b c d, lower a * (upper b * lower c * upper d) = A := by
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 ≠ 0 := by
      intro h
      simp [det_fin_two,h,hc] at hd
    let B := lower 1 * A
    have hB : B.det = 1 := by simp [B, det_mul, hd]
    have hC : B 1 0 ≠ 0 := by
      simp only [B,Matrix.mul_apply,Fin.sum_univ_two]
      simp [lower,hc,ha]
    refine ⟨-1,(B 0 0 - 1) / B 1 0,B 1 0,(B 1 1 - 1) / B 1 0,?_⟩
    rw [factor_three B hB hC]
    have hI : lower (-1) * lower 1 = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lower,Matrix.mul_apply,Fin.sum_univ_two]
    rw [show B = lower 1 * A from rfl,← mul_assoc,hI,one_mul]
  · refine ⟨0,(A 0 0 - 1) / A 1 0,A 1 0,(A 1 1 - 1) / A 1 0,?_⟩
    rw [lower_zero,one_mul,factor_three A hd hc]

theorem smooth_path (A : Mat) (hd : A.det = 1) :
    ∃ P : ℝ → Mat, ContDiff ℝ ∞ P ∧ (∀ t, (P t).det = 1) ∧ P 0 = 1 ∧ P 1 = A := by
  obtain ⟨a,b,c,d,h⟩ := factor_four A hd
  refine ⟨fun t => lower (t*a) * (upper (t*b) * lower (t*c) * upper (t*d)),
    ?_,by simp [det_mul],by simp,by simpa using h⟩
  have hs (v : ℂ) : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ) * v) :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact smooth_mul (smooth_lower.comp (hs a))
    (smooth_mul (smooth_mul (smooth_upper.comp (hs b)) (smooth_lower.comp (hs c)))
      (smooth_upper.comp (hs d)))

variable {M : ℂ → Mat} {h : ℝ}

def cut (h : ℝ) (z : ℂ) : ℝ := Real.smoothTransition (2 * (z.re/h) - 1/2)

theorem smooth_cut (h : ℝ) : ContDiff ℝ ∞ (cut h) := by
  have hr : ContDiff ℝ ∞ (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  exact Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (hr.div_const h)).sub contDiff_const)

theorem cut_left {z : ℂ} (hz : z.re/h ≤ 1/4) : cut h z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cut_right {z : ℂ} (hz : 3/4 ≤ z.re/h) : cut h z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- An initial frame on the fundamental strip, with overlap collars. -/
structure Strip (h : ℝ) (M : ℂ → Mat) where
  P : ℂ → Mat
  smooth : ContDiff ℝ ∞ P
  unimodular : ∀ z, (P z).det = 1
  left : ∀ z, z.re/h ≤ 1/4 → P z = 1
  right : ∀ z, 3/4 ≤ z.re/h → P z = M (z-h)

/-- Use the same cutoff in both factors.  At either endpoint the unwanted
factor cancels against the fixed middle matrix. -/
theorem strip_exists (h : ℝ) (hm : ContDiff ℝ ∞ M) (hd : ∀ z, (M z).det = 1) :
    Nonempty (Strip h M) := by
  obtain ⟨P,hP,hD,h₀,h₁⟩ := smooth_path _ (hd 0)
  have hu : IsUnit (M 0).det := by simp [hd]
  refine ⟨⟨fun z => P (cut h z) * (M 0)⁻¹ * M (cut h z • (z-h)), ?_, ?_, ?_, ?_⟩⟩
  · exact smooth_mul (smooth_mul (hP.comp (smooth_cut h)) contDiff_const)
      (hm.comp ((smooth_cut h).smul (contDiff_id.sub contDiff_const)))
  · intro z
    simp [det_mul,det_nonsing_inv,hd,hD]
  · intro z hz
    simp [cut_left hz,h₀,nonsing_inv_mul _ hu]
  · intro z hz
    simp [cut_right hz,h₁,mul_nonsing_inv _ hu]

private def step (h : ℝ) (hd : ∀ z, (M z).det = 1) : Equiv.Perm (ℂ → Mat) where
  toFun F z := M (z-h) * F (z-h)
  invFun F z := (M z)⁻¹ * F (z+h)
  left_inv F := by
    funext z
    simp [← mul_assoc, nonsing_inv_mul _ (show IsUnit (M z).det by simp [hd])]
  right_inv F := by
    funext z
    simp [← mul_assoc, mul_nonsing_inv _ (show IsUnit (M (z-h)).det by simp [hd])]

private def lift (h : ℝ) (hd : ∀ z, (M z).det = 1) (P : ℂ → Mat) (z : ℂ) : Mat :=
  (step h hd ^ ⌊z.re/h⌋) P z

theorem shift_re (hh : 0 < h) (z : ℂ) : (z+h).re/h = z.re/h + 1 := by
  rw [Complex.add_re,Complex.ofReal_re,add_div,div_self hh.ne']

private theorem lift_shift (hh : 0 < h) (hd : ∀ z, (M z).det = 1)
    (P : ℂ → Mat) (z : ℂ) : lift h hd P (z+h) = M z * lift h hd P z := by
  unfold lift
  rw [shift_re hh,Int.floor_add_one,add_comm ⌊z.re/h⌋,_root_.zpow_add,
      _root_.zpow_one,Equiv.Perm.mul_apply]
  change M (z+h-h) * (step h hd ^ ⌊z.re/h⌋) P (z+h-h) = _
  rw [add_sub_cancel_right]

private theorem lift_eq (hd : ∀ z, (M z).det = 1) (P : ℂ → Mat) (z : ℂ)
    (hz : 0 ≤ z.re/h) (hz' : z.re/h < 1) : lift h hd P z = P z := by
  have hn : ⌊z.re/h⌋ = 0 := Int.floor_eq_iff.mpr (by simp [hz,hz'])
  rw [lift,hn,_root_.zpow_zero,Equiv.Perm.one_apply]

private theorem lift_eq_collar (hh : 0 < h) (hd : ∀ z, (M z).det = 1)
    (S : Strip h M) (z : ℂ) (hz : -1/4 ≤ z.re/h) (hz' : z.re/h < 1) :
    lift h hd S.P z = S.P z := by
  rcases le_or_gt 0 (z.re/h) with h₁|h₁
  · exact lift_eq hd _ z h₁ hz'
  have hx := lift_shift hh hd S.P z
  have hy := shift_re hh z
  rw [lift_eq hd S.P (z+h) (by linarith) (by linarith),S.right _ (by linarith),
      add_sub_cancel_right] at hx
  have hy' := congrArg (fun A : Mat => (M z)⁻¹ * A) hx
  simp only [← mul_assoc,nonsing_inv_mul _ (show IsUnit (M z).det by simp [hd]),one_mul] at hy'
  rw [S.left z (by linarith),hy']

theorem of_strip (hh : 0 < h) {p : ℂ → Prop}
    (hp : ∀ z, p (z+h) ↔ p z) (h₀ : ∀ z, 0 ≤ z.re/h → z.re/h < 1 → p z)
    (z : ℂ) : p z := by
  have hper : Function.Periodic p (h : ℂ) := fun z => propext (hp z)
  rw [← hper.sub_int_mul_eq ⌊z.re/h⌋]
  have he : (z - (⌊z.re/h⌋ : ℂ) * h).re/h = Int.fract (z.re/h) := by
    simp [Complex.mul_re,sub_div,mul_div_cancel_right₀ _ hh.ne']
  exact h₀ _ (he.symm ▸ Int.fract_nonneg _) (he.symm ▸ Int.fract_lt_one _)

theorem smoothAt_shift_iff {E : ℂ → Mat} (hm : ContDiff ℝ ∞ M)
    (hd : ∀ z, (M z).det = 1) (he : ∀ z, E (z+h) = M z * E z) (z : ℂ) :
    ContDiffAt ℝ ∞ E (z+h) ↔ ContDiffAt ℝ ∞ E z := by
  constructor
  · intro hz
    have hE : ContDiffAt ℝ ∞ (fun w => E (w+h)) z :=
      hz.comp z (f := fun w : ℂ => w+h) (contDiffAt_id.add contDiffAt_const)
    refine (smoothAt_mul (smooth_inv hm hd).contDiffAt hE).congr_of_eventuallyEq ?_
    refine .of_forall fun w => ?_
    simp [he,← mul_assoc,nonsing_inv_mul _ (show IsUnit (M w).det by simp [hd])]
  · intro hz
    have hE : ContDiffAt ℝ ∞ (fun w => M w * E w) (z+h-h) := by
      rw [add_sub_cancel_right]
      exact smoothAt_mul hm.contDiffAt hz
    refine (hE.comp (z+h) (f := fun w : ℂ => w-h)
      (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq ?_
    refine .of_forall fun w => ?_
    simpa using he (w-h)

structure Frame (h : ℝ) (M : ℂ → Mat) where
  E : ℂ → Mat
  smooth : ContDiff ℝ ∞ E
  unimodular : ∀ z, (E z).det = 1
  shift : ∀ z, E (z+h) = M z * E z

theorem Strip.extend (hh : 0 < h) (hm : ContDiff ℝ ∞ M)
    (hd : ∀ z, (M z).det = 1) (S : Strip h M) :
    ∃ F : Frame h M, ∀ z, -1/4 ≤ z.re/h → z.re/h < 1 → F.E z = S.P z := by
  have he := lift_shift hh hd S.P
  have hc := lift_eq_collar hh hd S
  refine ⟨⟨lift h hd S.P, ?_, ?_, he⟩,hc⟩
  · rw [contDiff_iff_contDiffAt]
    refine of_strip hh (smoothAt_shift_iff hm hd he) ?_
    intro z hz hz'
    refine S.smooth.contDiffAt.congr_of_eventuallyEq ?_
    have hr : ContinuousAt (fun w : ℂ => w.re/h) z := by fun_prop
    filter_upwards [continuousAt_const.eventually_lt hr (show -1/4 < z.re/h by linarith),
      hr.eventually_lt continuousAt_const hz'] with w hw hw'
    exact hc w hw.le hw'
  · refine of_strip hh (p := fun z => (lift h hd S.P z).det = 1) ?_ ?_
    · intro z
      simp [he,det_mul,hd]
    · intro z hz hz'
      rw [lift_eq hd S.P z hz hz',S.unimodular]

theorem frame_exists (hh : 0 < h) (hm : ContDiff ℝ ∞ M) (hd : ∀ z, (M z).det = 1) :
    Nonempty (Frame h M) := by
  obtain ⟨S⟩ := strip_exists h hm hd
  obtain ⟨F,-⟩ := S.extend hh hm hd
  exact ⟨F⟩

theorem frame_exists_of_entire (hh : 0 < h) (hm : Differentiable ℂ M)
    (hd : ∀ z, (M z).det = 1) : Nonempty (Frame h M) :=
  frame_exists hh (hm.contDiff.restrict_scalars ℝ) hd

open scoped Real
open Complex (I)

/-- The same punctured-plane coordinate as in the end frames. -/
def project (h : ℝ) (z : ℂ) : ℂ := GaussianEnd.phase (z/h)

theorem project_ne (h : ℝ) (z : ℂ) : project h z ≠ 0 := GaussianEnd.phase_ne _

theorem project_exp (h : ℝ) (z : ℂ) :
    project h z = Complex.exp (z * (2 * π * I) / h) := by
  unfold project GaussianEnd.phase
  congr 1
  ring

theorem project_analytic (h : ℝ) (z : ℂ) : AnalyticAt ℂ (project h) z := by
  unfold project GaussianEnd.phase
  apply AnalyticAt.cexp'
  fun_prop

private theorem tau_ne : (2 * π * I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

theorem project_eq_iff (hh : h ≠ 0) (z w : ℂ) :
    project h z = project h w ↔ ∃ n : ℤ, z = w + n * (h : ℂ) := by
  have hh' := Complex.ofReal_ne_zero.mpr hh
  have ht := tau_ne
  rw [project_exp,project_exp,Complex.exp_eq_exp_iff_exists_int]
  apply exists_congr
  intro n
  rw [div_eq_iff hh',add_mul,div_mul_cancel₀ _ hh',mul_right_comm (n : ℂ),← add_mul]
  exact mul_left_inj' ht

theorem project_shift (hh : h ≠ 0) (z : ℂ) : project h (z+h) = project h z :=
  (project_eq_iff hh _ _).mpr ⟨1,by simp⟩

/-- A pointwise period becomes a fixed integer on a neighborhood. -/
theorem project_germ {f g : ℂ → ℂ} {a : ℂ} (hh : h ≠ 0)
    (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (he : ∀ᶠ w in 𝓝 a, project h (f w) = project h (g w)) :
    ∃ n : ℤ, ∀ᶠ w in 𝓝 a, f w = g w + n * (h : ℂ) := by
  obtain ⟨n,hn⟩ := (project_eq_iff hh _ _).mp he.self_of_nhds
  let d (w : ℂ) := (f w - (g w + n * (h : ℂ))) * (2 * π * I) / h
  have hd : ContinuousAt (fun w => (d w).im) a := by unfold d; fun_prop
  have h₀ : d a = 0 := by simp [d,hn]
  have ha : (d a).im ∈ Ioo (-π) π := by simp [h₀, Real.pi_pos]
  refine ⟨n,?_⟩
  filter_upwards [he, hd.preimage_mem_nhds (isOpen_Ioo.mem_nhds ha)] with w hw hw'
  have he' : project h (f w) = project h (g w + n * (h : ℂ)) :=
    hw.trans ((project_eq_iff hh _ _).mpr ⟨n,rfl⟩).symm
  rw [project_exp,project_exp,Complex.exp_eq_exp_iff_exp_sub_eq_one,← sub_div,← sub_mul] at he'
  have hw'' : (d w).im ∈ Ioo (-π) π := hw'
  have hz := Complex.log_exp hw''.1 hw''.2.le
  rw [show Complex.exp (d w) = 1 from he',Complex.log_one] at hz
  simpa [d, tau_ne, hh, sub_eq_zero] using hz.symm

/-- For any nonzero center a, the varying logarithm is evaluated near 1.
The constant log a does not require a common slit across all centers. -/
def sheet (h : ℝ) (a w : ℂ) : ℂ :=
  (Complex.log a + Complex.log (w/a)) * h / (2 * π * I)

variable {a b w : ℂ}

theorem project_sheet (hh : h ≠ 0) (ha : a ≠ 0) (hw : w ≠ 0) :
    project h (sheet h a w) = w := by
  rw [project_exp,sheet,div_mul_cancel₀ _ tau_ne,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hh),
      Complex.exp_add,Complex.exp_log ha,Complex.exp_log (div_ne_zero hw ha),mul_div_cancel₀ _ ha]

theorem sheet_analytic (h : ℝ) (ha : a ≠ 0) : AnalyticAt ℂ (sheet h a) a := by
  have hg : AnalyticAt ℂ (fun w : ℂ => w/a) a := analyticAt_id.div_const
  have hl := hg.clog (by simp [ha])
  exact ((analyticAt_const.add hl).mul analyticAt_const).div_const

theorem sheet_transition (hh : h ≠ 0) (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, b ≠ 0 ∧ ∃ n : ℤ, ∀ᶠ w in 𝓝 b,
      sheet h a w = sheet h b w + n * (h : ℂ) := by
  filter_upwards [(sheet_analytic h ha).eventually_analyticAt,
    continuousAt_id.eventually_ne ha] with b hb hb₀
  change b ≠ 0 at hb₀
  refine ⟨hb₀,project_germ hh hb.continuousAt (sheet_analytic h hb₀).continuousAt ?_⟩
  filter_upwards [continuousAt_id.eventually_ne hb₀] with w hw
  change w ≠ 0 at hw
  rw [project_sheet hh ha hw,project_sheet hh hb₀ hw]

theorem entire_iff {F : ℂ → Mat} :
    Differentiable ℂ F ↔ ∀ i j, Differentiable ℂ (fun z => F z i j) :=
  differentiable_pi.trans (forall_congr' fun _ => differentiable_pi)

theorem entire_mul {F G : ℂ → Mat} (hF : Differentiable ℂ F) (hG : Differentiable ℂ G) :
    Differentiable ℂ (fun z => F z * G z) := by
  apply entire_iff.mpr
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((entire_iff.mp hF i 0).mul (entire_iff.mp hG 0 j)).add
    ((entire_iff.mp hF i 1).mul (entire_iff.mp hG 1 j))

theorem entire_inv (hm : Differentiable ℂ M) (hd : ∀ z, (M z).det = 1) :
    Differentiable ℂ (fun z => (M z)⁻¹) := by
  have hM := entire_iff.mp hm
  apply entire_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def,hd,adjugate_fin_two]
  exacts [hM 1 1, hM 0 1, hM 1 0, hM 0 0]

open FrameSection (Vec)

theorem analytic_mulVec {A : ℂ → Mat} {v : ℂ → Vec} (hA : AnalyticAt ℂ A a)
    (hv : AnalyticAt ℂ v a) : AnalyticAt ℂ (fun w => A w *ᵥ v w) a := by
  have hA' (i j : Fin 2) : AnalyticAt ℂ (fun z => A z i j) a :=
    (analyticAt_pi_iff (f := fun j z => A z i j)).mp
      ((analyticAt_pi_iff (f := fun i z => A z i)).mp hA i) j
  have hv' := (analyticAt_pi_iff (f := fun i z => v z i)).mp hv
  apply AnalyticAt.pi (f := fun i w => (A w *ᵥ v w) i)
  intro i
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  exact ((hA' i 0).mul (hv' 0)).add ((hA' i 1).mul (hv' 1))

namespace Frame
variable (F : Frame h M)

include F in
theorem det_M (z : ℂ) : (M z).det = 1 := by
  have he := F.unimodular (z+h)
  rw [F.shift,det_mul,F.unimodular,mul_one] at he
  exact he

/-- All deck transformations act by entire unimodular matrices, including
the negative powers, without using a branch of the matrix logarithm. -/
theorem deck (hm : Differentiable ℂ M) (n : ℤ) :
    ∃ H : ℂ → Mat, Differentiable ℂ H ∧ (∀ z, (H z).det = 1) ∧
      ∀ z, F.E (z + n * (h : ℂ)) = H z * F.E z := by
  let P (c : ℂ) := ∃ H : ℂ → Mat, Differentiable ℂ H ∧ ∀ z, F.E (z+c) = H z * F.E z
  have hp : Function.Periodic P (h : ℂ) := by
    intro c
    apply propext
    have ht : Differentiable ℂ (fun z : ℂ => z+c) := differentiable_id.add_const c
    constructor
    · rintro ⟨H,hH,h⟩
      refine ⟨fun z => (M (z+c))⁻¹ * H z,entire_mul ((entire_inv hm F.det_M).comp ht) hH,?_⟩
      intro z
      rw [mul_assoc,← h,← add_assoc,F.shift,← mul_assoc,
        nonsing_inv_mul _ (show IsUnit (M (z+c)).det by simp [F.det_M]),one_mul]
    · rintro ⟨H,hH,h⟩
      refine ⟨fun z => M (z+c) * H z,entire_mul (hm.comp ht) hH,?_⟩
      intro z
      rw [← add_assoc,F.shift,h,mul_assoc]
  have h₀ : P 0 := ⟨fun _ => 1, differentiable_const _,by simp⟩
  have hn : P (n * (h : ℂ)) := by
    rw [← zero_add ((n : ℂ) * h),hp.int_mul n]
    exact h₀
  obtain ⟨H,hH,he⟩ := hn
  refine ⟨H,hH,?_,he⟩
  intro z
  have h₁ := F.unimodular (z + n * (h : ℂ))
  rwa [he,det_mul,F.unimodular,mul_one] at h₁

def chart (a w : ℂ) : Mat := F.E (sheet h a w)

@[simp] theorem chart_det (a w : ℂ) : (F.chart a w).det = 1 := F.unimodular _

theorem chart_smooth (ha : a ≠ 0) : ContDiffAt ℝ ∞ (F.chart a) a :=
  F.smooth.contDiffAt.comp a ((sheet_analytic h ha).contDiffAt.restrict_scalars ℝ)

theorem chart_transition (hh : h ≠ 0) (hm : Differentiable ℂ M) (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, ∃ H : ℂ → Mat, AnalyticAt ℂ H b ∧ (∀ w, (H w).det = 1) ∧
      ∀ᶠ w in 𝓝 b, F.chart a w = H w * F.chart b w := by
  filter_upwards [sheet_transition hh ha] with b hb
  obtain ⟨hb₀,n,hn⟩ := hb
  obtain ⟨L,hL,hd,he⟩ := F.deck hm n
  refine ⟨L ∘ sheet h b, (hL.analyticAt _).comp (sheet_analytic h hb₀),
    fun _ => hd _, ?_⟩
  filter_upwards [hn] with w hw
  rw [chart,hw,he]
  rfl

/-- Insert the germ of an arbitrary unimodular cap at the origin.  Only
the nonzero transitions are asserted here: compatibility at 0 and eventual
constancy at infinity are additional requirements on the capped frame. -/
def atlas (cap : ℂ → Mat) (hc : ∀ᶠ w in 𝓝 (0 : ℂ), (cap w).det = 1) :
    FrameSection.Atlas where
  B a := if a = 0 then cap else F.chart a
  invert a := by
    by_cases ha : a = 0
    · subst a
      filter_upwards [hc] with w hw
      simp [hw]
    · exact .of_forall fun w => by simp [ha]

variable {cap : ℂ → Mat} (hc : ∀ᶠ w in 𝓝 (0 : ℂ), (cap w).det = 1)

@[simp] theorem atlas_zero : (F.atlas cap hc).B 0 = cap := by simp [atlas]

theorem atlas_ne (ha : a ≠ 0) : (F.atlas cap hc).B a = F.chart a := by simp [atlas,ha]

theorem atlas_volume (a : ℂ) : ∀ᶠ w in 𝓝 a, ((F.atlas cap hc).B a w).det = 1 := by
  by_cases ha : a = 0
  · subst a
    rw [atlas_zero]
    exact hc
  · rw [atlas_ne _ _ ha]
    exact .of_forall (F.chart_det a)

theorem atlas_smooth (hcap : ContDiffAt ℝ ∞ cap 0) (a : ℂ) :
    ContDiffAt ℝ ∞ ((F.atlas cap hc).B a) a := by
  by_cases ha : a = 0
  · subst a
    rw [atlas_zero]
    exact hcap
  · rw [atlas_ne _ _ ha]
    exact F.chart_smooth ha

theorem atlas_transition (hh : h ≠ 0) (hm : Differentiable ℂ M) (ha : a ≠ 0) :
    ∀ᶠ b in 𝓝 a, ∃ H : ℂ → Mat, AnalyticAt ℂ H b ∧
      ∀ᶠ w in 𝓝 b, (F.atlas cap hc).B a w = H w * (F.atlas cap hc).B b w := by
  filter_upwards [F.chart_transition hh hm ha, continuousAt_id.eventually_ne ha] with b hb hb₀
  obtain ⟨L,hL,-,he⟩ := hb
  rw [F.atlas_ne hc ha,F.atlas_ne hc (show b ≠ 0 from hb₀)]
  exact ⟨L,hL,he⟩

/-- The geometric lift of a section in the global smooth frame. -/
def pullback (v : ℂ → Vec) (z : ℂ) : Vec := F.E z *ᵥ v (project h z)

theorem pullback_shift (hh : h ≠ 0) (v : ℂ → Vec) (z : ℂ) :
    F.pullback v (z+h) = M z *ᵥ F.pullback v z := by
  rw [pullback,project_shift hh,F.shift,pullback,mulVec_mulVec]

theorem pullback_analytic (hh : h ≠ 0) (hm : Differentiable ℂ M) {v : ℂ → Vec}
    (hv : FrameSection.Regular (F.atlas cap hc) v) (z : ℂ) :
    AnalyticAt ℂ (F.pullback v) z := by
  let a := project h z
  have ha : a ≠ 0 := project_ne _ _
  have hproj := project_analytic h z
  have hg := (sheet_analytic h ha).fun_comp (f := project h) hproj
  obtain ⟨n,hn⟩ := project_germ hh continuousAt_id hg.continuousAt
    (.of_forall fun w => (project_sheet hh ha (project_ne h w)).symm)
  obtain ⟨L,hL,-,he⟩ := F.deck hm n
  have hs := hv a
  rw [F.atlas_ne hc ha] at hs
  refine (analytic_mulVec ((hL.analyticAt _).fun_comp hg)
    (hs.fun_comp (f := project h) hproj)).congr ?_
  filter_upwards [hn] with w hw
  change w = sheet h a (project h w) + n * (h : ℂ) at hw
  have he' := he (sheet h a (project h w))
  rw [← hw] at he'
  simp only [pullback,he',chart,mulVec_mulVec]

end Frame

end CriticalAMO.SmoothCylinder
