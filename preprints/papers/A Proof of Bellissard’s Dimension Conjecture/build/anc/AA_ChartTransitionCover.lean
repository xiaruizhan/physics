module

public import AA_ChartTransitionOrdinary

/-! # Testing arbitrary complementary frames, directly on the cover

The complementary frame is not assumed to come from a function on the
punctured T-plane. We descend its ratio with the ordinary frame using
the h-periodicity after multiplication by the half phase.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ChartTransition
open Matrix Filter SmoothCylinder
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

variable {h e : ℝ} {A B C M W : ℂ → Mat} {F : SmoothCylinder.Frame h M}
  {s t : ℂ} {X : Mat}

/-- Regularity of an arbitrary entire complementary frame, measured in
the original sealed frame E, with interchanged lower coordinates. -/
structure Complement (F : SmoothCylinder.Frame h M) (A : ℂ → Mat) : Prop where
  entire : Differentiable ℂ A
  det : ∀ z, (A z).det ≠ 0
  input : ∀ z, A (z+h) = -M z * A z
  top : ∃ G : ℂ → Mat, AnalyticAt ℂ G 0 ∧ (G 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ z, project h z = w →
      coordinate 1 (half h z)⁻¹ (half h z) * ((F.E z)⁻¹ * A z) = G w
  bottom : ∃ G : ℂ → Mat, AnalyticAt ℂ G 0 ∧ (G 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ z, (project h z)⁻¹ = w →
      coordinate 0 (half h z) (half h z)⁻¹ * (swap * ((F.E z)⁻¹ * A z)) = G w

def relative (B A : ℂ → Mat) (z : ℂ) := (B z)⁻¹ * A z

theorem relative_entire (hb : Differentiable ℂ B) (hd : ∀ z, (B z).det = X.det)
    (ha : Differentiable ℂ A) : Differentiable ℂ (relative B A) := by
  have hu := entire_iff.mp hb
  apply entire_mul _ ha
  apply entire_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.inv_def,hd,adjugate_fin_two]
  exacts [(hu 1 1).const_mul _, (hu 0 1).const_mul _,
    (hu 1 0).const_mul _, (hu 0 0).const_mul _]

theorem relative_neg (hb : ∀ z, (B z).det ≠ 0) (hi : ∀ z, B (z+h) = M z * B z)
    (ha : ∀ z, A (z+h) = -M z * A z) (z : ℂ) :
    relative B A (z+h) = -relative B A z := by
  have he : A (z+h) = B (z+h) * (-relative B A z) := by
    rw [hi,ha,relative,mul_neg,neg_mul,mul_assoc,← mul_assoc (B z),
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hb z)),one_mul]
  rw [relative,he,← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hb _)),one_mul]

def descend (h : ℝ) (C : ℂ → Mat) (w : ℂ) :=
  half h (sheet h w w) • C (sheet h w w)

theorem descend_project (hh : h ≠ 0) (hc : ∀ z, C (z+h) = -C z) (z : ℂ) :
    descend h C (project h z) = half h z • C z := by
  have hp : Function.Periodic (fun y => half h y • C y) (h : ℂ) := by
    intro w
    simp only [half_shift hh,hc,neg_smul,smul_neg,neg_neg]
  obtain ⟨n,hn⟩ := (project_eq_iff hh _ z).mp
    (project_sheet hh (project_ne _ _) (project_ne _ _))
  rw [descend,hn]
  exact hp.int_mul n z

theorem descend_analytic (hh : h ≠ 0) (hc : ∀ z, C (z+h) = -C z)
    (ha : Differentiable ℂ C) {w : ℂ} (hw : w ≠ 0) :
    AnalyticAt ℂ (descend h C) w := by
  have hg : AnalyticAt ℂ (fun y => half h y • C y) (sheet h w w) :=
    (half_analytic _ _).smul (ha.analyticAt _)
  apply (hg.fun_comp (sheet_analytic h hw)).congr
  filter_upwards [continuousAt_id.eventually_ne hw] with v hv
  have he := descend_project hh hc (sheet h w v)
  rw [project_sheet hh hw (show v ≠ 0 from hv)] at he
  exact he.symm

theorem undo_coordinate (i : Fin 2) {y : ℂ} (hy : y ≠ 0) {L G : Mat}
    (he : coordinate i y⁻¹ y * L = G) : y • L = coordinate i (y^2) 1 * G := by
  have hd : coordinate i (y^2) 1 * coordinate i y⁻¹ y = y • (1 : Mat) := by
    fin_cases i <;> ext j l <;> fin_cases j <;> fin_cases l <;>
      simp [coordinate,sq,hy]
  rw [← he,← mul_assoc,hd,smul_mul_assoc,one_mul]

theorem analytic_col {y : ℂ} (ha : AnalyticAt ℂ A y) (j : Fin 2) :
    AnalyticAt ℂ (fun w => (A w).col j) y := by
  apply AnalyticAt.pi (f := fun i w => A w i j)
  intro i
  exact (analyticAt_pi_iff (f := fun j w => A w i j)).mp
    ((analyticAt_pi_iff (f := fun i w => A w i)).mp ha i) j

theorem CapFrame.col {i : Fin 2} (hc : CapFrame i W A) (j : Fin 2) :
    AtEnd i W (fun w => (A w).col j) := by
  obtain ⟨G,hG,-,hg⟩ := hc
  refine ⟨_,analytic_col hG j,?_⟩
  filter_upwards [hg] with w hw
  exact congrArg (fun M : Mat => M.col j) hw

namespace Standard
variable (p : Standard F W e s t X)
include p

theorem inv_basis (z : ℂ) : (inBasis F W X z).det ≠ 0 := (p.det z).trans_ne p.inv

theorem relative_eq (A : ℂ → Mat) (z : ℂ) :
    W (project h z) * X * relative (inBasis F W X) A z = (F.E z)⁻¹ * A z := by
  have h : W (project h z) * X = (F.E z)⁻¹ * inBasis F W X z := by
    rw [inBasis,SmoothCylinder.Frame.lift,← mul_assoc,← mul_assoc,
      nonsing_inv_mul _ (by simp [F.unimodular]),one_mul]
  rw [h,relative,mul_assoc,← mul_assoc (inBasis _ _ _ _),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (p.inv_basis _)),one_mul]

theorem switch_complement (hh : h ≠ 0) (ht : t ≠ 0) :
    Complement F (switch h s t (inBasis F W X)) := by
  obtain ⟨ha,-,hd,hi,-⟩ := p.complementary hh ht
  obtain ⟨⟨G,hG,hG₀,hg⟩,⟨L,hL,hL₀,hl⟩⟩ := p.caps ht
  have hx (z : ℂ) : (F.E z)⁻¹ * switch h s t (inBasis F W X) z =
      W (project h z) * X * D (half h 1) s t (half h z) := by
    rw [switch,inBasis,SmoothCylinder.Frame.lift,← mul_assoc,← mul_assoc,← mul_assoc,
      nonsing_inv_mul _ (by simp [F.unimodular]),one_mul]
  refine ⟨ha,hd,hi,⟨G,hG,hG₀,?_⟩,⟨L,hL,hL₀,?_⟩⟩
  · filter_upwards [hg] with w hw z hz
    rw [hx,hz]
    exact hw _ ((half_sq h z).trans hz)
  · filter_upwards [hl,p.lower_eq] with w hw hw' z hz
    have hy := hw (half h z)⁻¹ (by rw [inv_pow,half_sq,hz])
    rw [hw',inv_inv,← hz,inv_inv] at hy
    rw [hx]
    simpa only [hz,mul_assoc] using hy

variable (hh : h ≠ 0) (a : Complement F A)
include hh a

theorem descended (z : ℂ) :
    descend h (relative (inBasis F W X) A) (project h z) =
      half h z • relative (inBasis F W X) A z :=
  descend_project hh (relative_neg p.inv_basis p.input a.input) z

theorem descended_top :
    CapFrame 1 (fun w => W w * X) (descend h (relative (inBasis F W X) A)) := by
  obtain ⟨G,hG,h₀,hg⟩ := a.top
  refine ⟨G,hG,h₀,?_⟩
  filter_upwards [hg,self_mem_nhdsWithin] with w hw hn
  obtain ⟨z,rfl⟩ : ∃ z, project h z = w := ⟨_,project_sheet hh hn hn⟩
  rw [p.descended hh a,mul_smul_comm,p.relative_eq]
  simpa only [half_sq] using undo_coordinate 1 (half_ne h z) (hw z rfl)

theorem descended_bottom :
    CapFrame 0 (fun w => lower W w * X)
      (fun w => w • descend h (relative (inBasis F W X) A) w⁻¹) := by
  obtain ⟨G,hG,h₀,hg⟩ := a.bottom
  refine ⟨G,hG,h₀,?_⟩
  filter_upwards [hg,p.lower_eq,self_mem_nhdsWithin] with w hw hl hn
  obtain ⟨z,rfl⟩ : ∃ z, (project h z)⁻¹ = w :=
    ⟨sheet h w⁻¹ w⁻¹,by rw [project_sheet hh (inv_ne_zero hn) (inv_ne_zero hn),inv_inv]⟩
  have hs : (project h z)⁻¹ * half h z = (half h z)⁻¹ := by
    rw [← half_sq,sq,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ (half_ne _ _),mul_one]
  rw [hl,inv_inv,p.descended hh a,smul_smul,hs,mul_smul_comm,mul_assoc,
    mul_assoc (swap) (W _),← mul_assoc (W _) X,p.relative_eq]
  have hu := undo_coordinate 0 (inv_ne_zero (half_ne h z))
    (L := swap * ((F.E z)⁻¹ * A z)) (G := G (project h z)⁻¹) (by simpa using hw z rfl)
  simpa only [inv_pow,half_sq] using hu

theorem descended_section (j : Fin 2) :
    let K := descend h (relative (inBasis F W X) A)
    ChartSection (fun w => W w * X) (fun w => lower W w * X)
      (fun τ => (τ⁻¹ • K (τ^2)).col j) := by
  have hd := relative_entire p.entire p.det a.entire
  have hc := relative_neg p.inv_basis p.input a.input
  exact ⟨_,fun _ hz => (analytic_col (descend_analytic hh hc hd hz) j).differentiableAt,
    (p.descended_top hh a).col j,(p.descended_bottom hh a).col j,fun _ _ => rfl⟩

omit hh in
theorem descended_det {τ : ℂ} (hτ : τ ≠ 0) :
    (τ⁻¹ • descend h (relative (inBasis F W X) A) (τ^2)).det ≠ 0 := by
  rw [descend,det_smul,det_smul,relative,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]
  have hz : ∀ z, (inBasis F W X z).det ≠ 0 := p.inv_basis
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hτ))
    (mul_ne_zero (pow_ne_zero _ (half_ne _ _)) (mul_ne_zero (inv_ne_zero (hz _)) (a.det _)))

/-- An arbitrary complementary solution satisfying the two cap
conditions forces the ordinary chart to be off the Harper line. -/
theorem parameter_ne : s*t ≠ 0 := by
  refine p.overlap_criterion.mp
    ⟨fun τ => τ⁻¹ • descend h (relative (inBasis F W X) A) (τ^2),
      p.descended_section hh a,fun τ hτ => p.descended_det a hτ⟩

omit a in
/-- No a priori descent, Laurent truncation or output condition is
assumed for the competitor. The explicit switch gives sufficiency. -/
theorem complement_iff : (∃ A, Complement F A) ↔ s*t ≠ 0 := by
  constructor
  · rintro ⟨A,hA⟩
    exact p.parameter_ne hh hA
  · intro h
    exact ⟨_,p.switch_complement hh (right_ne_zero_of_mul h)⟩

end Standard

open FrameSection FrameSection.Translation

variable {r R : ℝ} {u : ℂ → Vec} {d : ℂ}

theorem matrixGerm_analytic (hg : MatrixGerm A 0) : AnalyticAt ℂ A 0 := by
  apply AnalyticAt.pi (f := fun i w => A w i)
  intro i
  exact AnalyticAt.pi (f := fun j w => A w i j) (hg i)

theorem top_columns (N : F.Normalized r R) (x y : Vec) (w τ : ℂ) :
    coordinate 1 τ⁻¹ τ * columns x y =
      columns (topChart (F.capped r R) w τ x) (topChart (F.capped r R) w τ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [topChart,N.zero_chart,columns,coordinate]

theorem bottom_columns (N : F.Normalized r R) (x y : Vec) {w : ℂ} (τ : ℂ)
    (hw : ∀ v, F.J (conj w) v = star v) :
    coordinate 0 τ⁻¹ τ * (swap * columns x y) =
      swap * columns (bottomChart N.reality w τ x) (bottomChart N.reality w τ y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bottomChart,topChart,N.zero_chart,SmoothCylinder.Frame.Normalized.reality,
      hw,columns,coordinate,swap,Matrix.mul_apply,Fin.sum_univ_two]

theorem anti_complement (N : F.Normalized r R)
    (p : N.translation.AntiFramed (half h 1) u e d) :
    Complement F (N.liftAnti u) := by
  have ha := N.anti_solution p
  obtain ⟨G,hG,h₀,hg⟩ := p.top
  obtain ⟨L,hL,h₁,hl⟩ := p.bottom
  have hx (z : ℂ) : (F.E z)⁻¹ * N.liftAnti u z =
      N.translation.antiFrame (half h 1) u (half h z) := by
    rw [SmoothCylinder.Frame.Normalized.liftAnti,← mul_assoc,
      nonsing_inv_mul _ (by simp [F.unimodular]),one_mul]
  refine ⟨fun z => (ha.entire z).differentiableAt,fun z => (ha.det z).trans_ne ha.det_ne,
    ha.input,⟨G,matrixGerm_analytic hG,h₀,?_⟩,⟨fun w => swap * L w,
      RealUpper.analytic_matrix_mul analyticAt_const (matrixGerm_analytic hL),
      by rw [det_mul]; exact mul_ne_zero (by simp [swap,det_fin_two]) h₁,?_⟩⟩
  · filter_upwards [hg] with w hw z hz
    rw [hx,antiFrame,top_columns N _ _ w]
    exact hw _ ((half_sq h z).trans hz)
  · have hc : Tendsto (conj : ℂ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa using (Complex.continuous_conj.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with w hw
        simpa using hw
    filter_upwards [hl,hc.eventually N.near_zero] with w hw hv z hz
    have hy := hw (half h z)⁻¹ (by rw [inv_pow,half_sq,hz])
    simp only [inv_inv] at hy
    have hj := bottom_columns N (first u (half h z))
      (N.translation.second (half h 1) u (half h z)) (half h z)⁻¹ hv.2
    rw [inv_inv,hy] at hj
    rw [hx,antiFrame]
    exact hj

theorem nontrivial_complement (N : F.Normalized r R)
    (hn : ¬ CriticalAMO.Frame.Framed (F.capped r R)) :
    ∃ A E d, Complement F A ∧ AntiSolution h M A E d := by
  rcases N.alternative (half_sq h 1) with hf|⟨u,E,d,p⟩
  · exact (hn hf).elim
  exact ⟨_,E,d,anti_complement N p,N.anti_solution p⟩

open RealUpper Monodromy

/-- On every actual construction, either the ordinary chart exists
and the complementary one is characterized by the *ordinary* output,
or only the complementary one exists, with Harper output. -/
theorem actual_coverage {k : ℝ} (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (C : Construction h e s k) :
    let F := C.D.F
    let ordinary := CriticalAMO.Frame.Framed (F.capped (C.D.δ/2) (2*C.D.δ⁻¹))
    (ordinary ∧ ∃ W E u v X, Standard F W E u v X ∧
      ((∃ A, Complement F A) ↔ u*v ≠ 0)) ∨
    (¬ ordinary ∧ ∃ A E d, Complement F A ∧ AntiSolution h (realTransfer e s k) A E d) := by
  intro F ordinary
  by_cases hf : ordinary
  · obtain ⟨W,p⟩ := SmoothCylinder.Frame.ordinary_exists hf
    obtain ⟨E,u,v,X,hp⟩ := ordinary_standard hs he hh C.N hf p
    exact .inl ⟨hf,W,E,u,v,X,hp,hp.complement_iff hh.ne'⟩
  exact .inr ⟨hf,nontrivial_complement C.N hf⟩

end CriticalAMO.ChartTransition
