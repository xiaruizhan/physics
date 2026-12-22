module

public import AA_ChartAlignment

/-! # Lifts over an aligned input

A real periodic entry with a removable upper end is constant by
reflection. This also applies to the square of an antiperiodic entry.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartChoice
open Matrix Filter SmoothCylinder RealUpper
open Tangent (Mat)
open ChartTransition (relative relative_entire)
open SmoothCylinder.Frame.Ordinary (lifted_shift)
open OrdinaryRigidity (framed)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' E : ℝ} {s s' D : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'}
  {J R : Mat} {A B M N W V : ℂ → Mat}

theorem periodic_constant {f g : ℂ → ℂ} (hh : h ≠ 0)
    (he : Differentiable ℂ f) (hp : Function.Periodic f (h : ℂ))
    (hr : ∀ z, conj (f (conj z)) = f z)
    (hg : AnalyticAt ℂ g 0)
    (hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → f z = g t) :
    ∀ z, f z = g 0 := by
  let F (t : ℂ) := f (sheet h t t)
  have hF (z : ℂ) : F (project h z) = f z := by
    obtain ⟨n,hn⟩ := (project_eq_iff hh _ z).mp
      (project_sheet hh (project_ne _ _) (project_ne _ _))
    unfold F
    rw [hn]
    exact hp.int_mul n z
  have ha : FrameWronskian.Hol F := by
    intro w hw
    apply AnalyticAt.differentiableAt
    apply ((he.analyticAt _).fun_comp (sheet_analytic h hw)).congr
    filter_upwards [continuousAt_id.eventually_ne hw] with t ht
    have h₀ := hF (sheet h w t)
    rw [project_sheet hh hw (show t ≠ 0 from ht)] at h₀
    exact h₀.symm
  have hb : F =ᶠ[𝓝[≠] (0 : ℂ)] g := by
    filter_upwards [hm,self_mem_nhdsWithin] with w hw hn
    exact hw _ (project_sheet hh hn hn)
  have hc := FrameWronskian.reflected_const ha hg.differentiableAt hb (by
    intro w hw
    have hn := norm_pos_iff.mp (zero_lt_one.trans_le hw)
    obtain ⟨z,rfl⟩ : ∃ z, project h z = w := ⟨_,project_sheet hh hn hn⟩
    rw [← SmoothCylinder.Frame.project_conj,hF,hF,← hr z,Complex.norm_conj])
  exact fun z => (hF z).symm.trans (hc _ (project_ne h z))

structure Lift (h : ℝ) (M A : ℂ → Mat) : Prop where
  entire : Differentiable ℂ A
  det : ∀ z, (A z).det = (A 0).det
  inv : ∀ z, (A z).det ≠ 0
  real : ∀ z, (A (conj z)).map (starRingEnd ℂ) = A z
  input : ∀ z, A (z+h) = M z * A z

theorem ordinary_lift (hw : c.IsOrdinary W) :
    Lift h (realTransfer e s k) (c.D.F.lift W) :=
  ⟨hw.lifted_entire c.N,fun z => by rw [hw.lifted_det,hw.lifted_det],
    fun z => by rw [hw.lifted_det]; exact one_ne_zero,
    hw.lifted_real c.N (framed hw),lifted_shift c.N W⟩

theorem anti_lift (hu : AntiSolution h M A E D) : Lift h (-M) A :=
  ⟨fun z => (hu.entire z).differentiableAt,fun z => (hu.det z).trans (hu.det 0).symm,
    fun z => (hu.det z).trans_ne hu.det_ne,hu.real,hu.input⟩

def compare (A B : ℂ → Mat) (J : Mat) := relative A (fun z => J * B z)

namespace Lift

theorem entire_compare (a : Lift h M A) (b : Lift h N B) (J : Mat) :
    Differentiable ℂ (compare A B J) :=
  relative_entire (X := A 0) a.entire a.det (entire_mul (differentiable_const J) b.entire)

theorem factor (a : Lift h M A) (B : ℂ → Mat) (J : Mat) (z : ℂ) :
    J * B z = A z * compare A B J z := by
  rw [compare,relative,← mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (a.inv z)),one_mul]

theorem real_compare (a : Lift h M A) (b : Lift h N B)
    (hj : J.map (starRingEnd ℂ) = J) (z : ℂ) :
    (compare A B J (conj z)).map (starRingEnd ℂ) = compare A B J z := by
  have hi : ((A (conj z))⁻¹).map (starRingEnd ℂ) = (A z)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← a.real z,← Matrix.map_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.inv _))]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  simp only [compare,relative,Matrix.map_mul,hi,hj,b.real]

theorem periodic (a : Lift h M A) (b : Lift h N B)
    (hm : ∀ z, M z * J = J * N z) : Function.Periodic (compare A B J) (h : ℂ) := by
  intro z
  have he : J * B (z+h) = A (z+h) * compare A B J z := by
    rw [b.input,a.input,← mul_assoc,← hm,mul_assoc,a.factor B J z,mul_assoc]
  have hc := congrArg (fun T : Mat => (A (z+h))⁻¹ * T) he
  simpa only [compare,relative,← mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.inv _)),one_mul] using hc

theorem inv_compare (a : Lift h M A) (b : Lift h N B)
    (hj : J.det ≠ 0) (z : ℂ) : (compare A B J z).det ≠ 0 := by
  simp [compare,relative,det_mul,a.inv,b.inv,hj]

theorem unique (a : Lift h M A) (b : Lift h N B)
    (hh : h ≠ 0) (hj : J.det ≠ 0) (hr : J.map (starRingEnd ℂ) = J)
    (hm : ∀ z, M z * J = J * N z)
    (hw : AnalyticAt ℂ W 0) (hw₀ : (W 0).det ≠ 0) (hv : AnalyticAt ℂ V 0)
    (hcap : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t →
      ∃ U : Mat, A z = U * W t ∧ J * B z = U * R * V t) :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ z, J * B z = A z * L := by
  let K (t : ℂ) := (W t)⁻¹ * R * V t
  have hk : AnalyticAt ℂ K 0 :=
    analytic_matrix_mul (analytic_matrix_mul (ChartTransition.inverse_analytic hw hw₀)
      analyticAt_const) hv
  have hu := (ChartTransition.det_analytic hw).continuousAt.eventually_ne hw₀
  have hK : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → compare A B J z = K t := by
    filter_upwards [hcap,hu.filter_mono nhdsWithin_le_nhds] with t ht hn z hz
    obtain ⟨U,h₁,h₂⟩ := ht z hz
    have he : J * B z = A z * K t := by
      simp only [h₂,h₁,K,mul_assoc,← mul_assoc (W t) (W t)⁻¹,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mul]
    rw [compare,relative,he,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (a.inv _)),
      one_mul]
  have hc (z : ℂ) : compare A B J z = K 0 := by
    ext i j
    have ha := (analyticAt_pi_iff (f := fun j t => K t i j)).mp
      ((analyticAt_pi_iff (f := fun i t => K t i)).mp hk i) j
    refine periodic_constant (f := fun y => compare A B J y i j) hh
      (entire_iff.mp (a.entire_compare b J) i j)
      (fun y => congrArg (fun T : Mat => T i j) (a.periodic b hm y))
      (fun y => congrArg (fun T : Mat => T i j) (a.real_compare b hr y)) ha ?_ z
    filter_upwards [hK] with t ht w hw
    rw [ht w hw]
  refine ⟨K 0,by rw [← hc 0]; exact a.inv_compare b hj 0,fun z => ?_⟩
  rw [← hc z,← a.factor B J]

end Lift

theorem entry {K : ℂ → Mat} (hk : AnalyticAt ℂ K 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun t => K t i j) 0 :=
  (analyticAt_pi_iff (f := fun j t => K t i j)).mp
    ((analyticAt_pi_iff (f := fun i t => K t i)).mp hk i) j

theorem half_zero {f g : ℂ → ℂ} (hh : h ≠ 0)
    (he : Differentiable ℂ f) (hp : ∀ z, f (z+h) = -f z)
    (hr : ∀ z, conj (f (conj z)) = f z)
    (hg : AnalyticAt ℂ g 0)
    (hm : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → f z = half h z * g t) :
    ∀ z, f z = 0 := by
  have hc := periodic_constant (f := fun z => f z ^ 2)
    (g := fun t => t * g t ^ 2) hh (he.pow 2)
    (fun z => by simp only [hp,neg_sq]) (fun z => by rw [map_pow,hr])
    (analyticAt_id.mul (hg.pow 2)) (by
      filter_upwards [hm] with t ht z hz
      rw [ht z hz,mul_pow,half_sq,hz])
  simpa using hc

/-- In the first row, the second column of the Harper shift has no
pole. In particular the upper-left entry of V vanishes at the origin. -/
theorem harper_first (b : AntiRigidity.Top d B V)
    (v : AntiSolution h (realTransfer e' s' k') B E D) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), V t 0 0 = -(t/half h 1) * V (project h 1*t) 0 1 := by
  filter_upwards [b.shift v] with t ht
  simpa [OrdinaryRigidity.gauge,FrameSection.Translation.harperMatrix,
    Matrix.mul_apply,Fin.sum_univ_two] using
    congrArg (fun T : Mat => T 0 1) ht.symm

namespace Aligned
variable (hA : Aligned c d J R)
include hA

theorem ordinary (hw : c.IsOrdinary W) (hv : d.IsOrdinary V) :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ z, J * d.D.F.lift V z = c.D.F.lift W z * L := by
  refine (ordinary_lift hw).unique (R := R) (ordinary_lift hv) c.N.freq hA.inv hA.real
    hA.input (hw.near_top c.N) ((hw.det 0).trans_ne one_ne_zero) (hv.near_top d.N) ?_
  filter_upwards [hA.top] with t ht z hz
  exact ⟨c.D.F.E z,by rw [SmoothCylinder.Frame.lift,hz],
    by rw [SmoothCylinder.Frame.lift,← mul_assoc,ht z hz,hz]⟩

theorem anti {E' : ℝ} {D' : ℂ} (ha : ChartTransition.Complement c.D.F A)
    (hb : ChartTransition.Complement d.D.F B)
    (u : AntiSolution h (realTransfer e s k) A E D)
    (v : AntiSolution h (realTransfer e' s' k') B E' D') :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ z, J * B z = A z * L := by
  obtain ⟨W,a⟩ := AntiRigidity.top_exists ha
  obtain ⟨V,b⟩ := AntiRigidity.top_exists hb
  refine (anti_lift u).unique (R := R) (anti_lift v) c.N.freq hA.inv hA.real
    (fun z => by simp only [Pi.neg_apply,neg_mul,mul_neg,hA.input])
    a.analytic a.unit b.analytic ?_
  filter_upwards [hA.top,a.factor,b.factor] with t ht h₁ h₂ z hz
  have he : ChartTransition.halfGauge (half h z) * R =
      R * ChartTransition.halfGauge (half h z) := by
    simpa [ChartTransition.halfGauge,GaussianEnd.diag] using hA.diag (half h z)⁻¹
  refine ⟨AntiRigidity.front c z,h₁ z hz,?_⟩
  rw [h₂ z hz,AntiRigidity.front,AntiRigidity.front,← mul_assoc,← mul_assoc,ht z hz,
    mul_assoc (c.D.F.E z),← he,← mul_assoc]

theorem mixed_factor (b : AntiRigidity.Top d B V) (W : ℂ → Mat) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t →
      compare (c.D.F.lift W) B J z =
        (W t)⁻¹ * R * (ChartTransition.halfGauge (half h z) * V t) := by
  filter_upwards [hA.top,b.factor] with t ht hb z hz
  rw [compare,relative,hb z hz,AntiRigidity.front,← mul_assoc J,← mul_assoc J,ht z hz,
    SmoothCylinder.Frame.lift,hz,Matrix.mul_inv_rev]
  simp only [mul_assoc,← mul_assoc (c.D.F.E z)⁻¹ (c.D.F.E z),
    nonsing_inv_mul _ (by simp [c.D.F.unimodular] : IsUnit (c.D.F.E z).det),one_mul]

/-- The mixed ratio is antiperiodic. Its first column is O(τ), hence
the squares of its entries descend and vanish at the upper end.
Reflection forces that column to be identically zero. -/
theorem mixed (hw : c.IsOrdinary W) (hb : ChartTransition.Complement d.D.F B)
    (v : AntiSolution h (realTransfer e' s' k') B E D) : False := by
  obtain ⟨V,b⟩ := AntiRigidity.top_exists hb
  let A := c.D.F.lift W
  let K (t : ℂ) := (W t)⁻¹ * R
  have hk : AnalyticAt ℂ K 0 := analytic_matrix_mul
    (ChartTransition.inverse_analytic (hw.near_top c.N) ((hw.det 0).trans_ne one_ne_zero))
    analyticAt_const
  have hv : AnalyticAt ℂ (fun t => V (project h 1*t)) 0 :=
    b.analytic.comp_of_eq (f := fun t => project h 1*t) (by fun_prop) (mul_zero _)
  have a := ordinary_lift hw
  have hneg (z : ℂ) : compare A B J (z+h) = -compare A B J z := by
    refine ChartTransition.relative_neg (A := fun z => J * B z) a.inv a.input ?_ z
    intro w
    simp only [v.input,neg_mul,mul_neg,← mul_assoc,hA.input]
  have vanish (i : Fin 2) : compare A B J 0 i 0 = 0 := by
    let g (t : ℂ) := K t i 0 * (-(half h 1)⁻¹ * V (project h 1*t) 0 1) +
      K t i 1 * V t 1 0
    have hg : AnalyticAt ℂ g 0 :=
      ((entry hk i 0).mul (analyticAt_const.mul (entry hv 0 1))).add
        ((entry hk i 1).mul (entry b.analytic 1 0))
    refine half_zero (f := fun z => compare A B J z i 0) c.N.freq
      (entire_iff.mp (a.entire_compare (anti_lift v) J) i 0)
      (fun z => congrArg (fun T : Mat => T i 0) (hneg z))
      (fun z => congrArg (fun T : Mat => T i 0) (a.real_compare (anti_lift v) hA.real z))
      hg ?_ 0
    filter_upwards [hA.mixed_factor b W,harper_first b v] with t ht hp z hz
    unfold A
    rw [ht z hz]
    change (K t * (ChartTransition.halfGauge (half h z) * V t)) i 0 = _
    simp [g,ChartTransition.halfGauge,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two,hp]
    rw [← hz,← half_sq]
    have hn := half_ne h z
    field_simp
  apply a.inv_compare (anti_lift v) hA.inv 0
  rw [det_fin_two,vanish 0,vanish 1]
  ring

end Aligned
end CriticalAMO.Monodromy.ChartChoice
