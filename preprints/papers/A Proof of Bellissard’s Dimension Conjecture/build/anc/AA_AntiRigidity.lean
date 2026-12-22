module

public import AA_OrdinaryRigidity
public import AA_ChartTransitionCover

/-! # Uniqueness of the complementary Harper output (Frame §4)

At the upper end multiplication on the right of the sealed frame by
diag(τ⁻¹,τ) changes its Gaussian to G/τ. The unit-step multiplier then
has parameter T/H. The regular factor is a germ in T, not in τ.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.AntiRigidity
open Matrix Filter SmoothCylinder GaussianEnd RealUpper
open Tangent (Mat)
open Complex (I)
open CriticalAMO.Frame (Cap twist_of_output compare_inputs)
open ChartTransition (Complement coordinate halfGauge gauge_end)
open FrameSection.Translation (harperMatrix)
open OrdinaryRigidity (gauge diagonal_gauge twist_diag inverse_gauge cap_of_factors mirror_cap read_real)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' E : ℝ} {s s' D D' : ℂ}
    {c : Construction h e s k} {d : Construction h e' s' k'}
    {A B W V : ℂ → Mat}

def front (c : Construction h e s k) (z : ℂ) :=
  c.D.F.E z * halfGauge (half h z)

theorem front_det (c : Construction h e s k) (z : ℂ) : (front c z).det = 1 := by
  rw [front,det_mul,c.D.F.unimodular,one_mul]
  simp [halfGauge,det_fin_two,half_ne]

theorem front_top (c : Construction h e s k) (z : ℂ) (hz : ‖project h z‖ < c.D.δ) :
    front c z = c.outer (phase z) * GaussianEnd.diag (gaussian h z / half h z) := by
  rw [front,c.split_top hz,div_eq_mul_inv,diag_mul,mul_assoc]
  simp [GaussianEnd.diag,halfGauge]

theorem front_shift (c : Construction h e s k) (z : ℂ)
    (ht : c.D.F.L (project h z) = !![-project h z,0;0,-1/project h z]) :
    front c (z+1) = front c z * Matrix.diagonal (gauge (-(project h z / half h 1))) := by
  rw [twist_diag]
  exact (gauge_end c.N.freq (c.D.F.shift z) ((c.N.E_L z).symm.trans (by rw [ht]))).2

structure Top (c : Construction h e s k) (A W : ℂ → Mat) : Prop where
  analytic : AnalyticAt ℂ W 0
  unit : (W 0).det ≠ 0
  factor : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t → A z = front c z * W t

theorem top_exists (ha : Complement c.D.F A) : ∃ W, Top c A W := by
  obtain ⟨W,hw,h₀,he⟩ := ha.top
  refine ⟨W,hw,h₀,?_⟩
  filter_upwards [he] with t ht z hz
  have hi : halfGauge (half h z) * coordinate 1 (half h z)⁻¹ (half h z) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [halfGauge, coordinate, Matrix.mul_apply, Fin.sum_univ_two,half_ne]
  rw [front,← ht z hz,mul_assoc,← mul_assoc (halfGauge _),hi,one_mul,
    ← mul_assoc,mul_nonsing_inv _ (by simp [c.D.F.unimodular]),one_mul]

theorem rot (h : ℝ) :
    Tendsto (fun t : ℂ => project h 1 * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t : ℂ => project h 1 * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_ne_zero (project_ne _ _) ht

theorem Top.shift (a : Top c A W) (u : AntiSolution h (realTransfer e s k) A E D) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Matrix.diagonal (gauge (-(t/half h 1))) * W (project h 1*t) =
      W t * harperMatrix E (half h 1) t := by
  filter_upwards [a.factor,(rot h).eventually a.factor,c.N.near_zero,self_mem_nhdsWithin]
    with t ht ht' hl hn
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_,project_sheet c.N.freq hn hn⟩
  have he := u.output z
  rw [ht z rfl,ht' (z+1) (SmoothCylinder.Frame.project_add_one h z),front_shift c z hl.1] at he
  have hc := congrArg (fun M : Mat => (front c z)⁻¹ * M) he
  simpa only [← mul_assoc,nonsing_inv_mul _ (by simp [front_det] : IsUnit (front c z).det),
    one_mul] using hc

def ratio (A B : ℂ → Mat) (z : ℂ) := A z * (B z)⁻¹

theorem Top.twist (a : Top c A W) (b : Top d B V)
    (u : AntiSolution h (realTransfer e s k) A E D)
    (v : AntiSolution h (realTransfer e' s' k') B E D') :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      Matrix.diagonal (gauge (-(t/half h 1))) * ratio W V (project h 1*t) =
        ratio W V t * Matrix.diagonal (gauge (-(t/half h 1))) := by
  have hi : ∀ᶠ t in 𝓝[≠] (0 : ℂ), IsUnit (V t).det := by
    simp only [isUnit_iff_ne_zero]
    exact ((ChartTransition.det_analytic b.analytic).continuousAt.eventually_ne b.unit).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [a.shift u,b.shift v,hi,(rot h).eventually hi] with t hp hq h₁ h₂
  exact twist_of_output (Φ := W) (Ψ := V) (J := fun t => (V t)⁻¹)
    (N := harperMatrix E (half h 1)) (D := fun t => Matrix.diagonal (gauge (-(t/half h 1))))
    (ρ := project h 1) (z := t) hp hq (mul_nonsing_inv _ h₂) (nonsing_inv_mul _ h₁)

theorem scale_ne (h : ℝ) (z : ℂ) : gaussian h z / half h z ≠ 0 :=
  div_ne_zero (gaussian_ne h z) (half_ne h z)

theorem upper_cap (hh : 0 < h) (ha : Complement c.D.F A) (hb : Complement d.D.F B)
    (u : AntiSolution h (realTransfer e s k) A E D)
    (v : AntiSolution h (realTransfer e' s' k') B E D') :
    ∀ᶠ Y : ℝ in atTop, Nonempty (Cap (ratio A B) {z | Y ≤ z.im}) := by
  obtain ⟨W,a⟩ := top_exists ha
  obtain ⟨V,b⟩ := top_exists hb
  have hg : AnalyticAt ℂ (ratio W V) 0 :=
    analytic_matrix_mul a.analytic (ChartTransition.inverse_analytic b.analytic b.unit)
  have hH : ‖half h 1‖ = 1 := by simp [half,Complex.norm_exp]
  refine cap_of_factors c d hh hH (scale_ne h) hg (a.twist b u v) ?_
  filter_upwards [a.factor,b.factor] with t h₁ h₂ z hz hc hd
  simp only [ratio,h₁ z hz,h₂ z hz,front_top c z hc,front_top d z hd,
    Matrix.mul_inv_rev, inverse_gauge (scale_ne h z), diagonal_gauge, mul_assoc]

theorem ratio_real (u : AntiSolution h (realTransfer e s k) A E D)
    (v : AntiSolution h (realTransfer e' s' k') B E D') (z : ℂ) :
    (ratio A B (conj z)).map (starRingEnd ℂ) = ratio A B z := by
  have hi : ((B (conj z))⁻¹).map (starRingEnd ℂ) = (B z)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← v.real z,← Matrix.map_mul,nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr ((v.det _).trans_ne v.det_ne))]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [ratio,Matrix.map_mul,hi,u.real,ratio]

theorem ratio_entire (ha : Complement c.D.F A) (hb : Complement d.D.F B)
    (v : AntiSolution h (realTransfer e' s' k') B E D') :
    Differentiable ℂ (ratio A B) := by
  have hi := ChartTransition.relative_entire (X := B 0) hb.entire
    (fun z => (v.det z).trans (v.det 0).symm) (differentiable_const (1 : Mat))
  unfold ChartTransition.relative at hi
  simp only [mul_one] at hi
  exact entire_mul ha.entire hi

/-- The same negative sign occurs on both inputs, and the same phase
shift on both Harper outputs. The two determinant constants need
neither agree nor be one. -/
theorem unique (hh : 0 < h) (ha : Complement c.D.F A) (hb : Complement d.D.F B)
    (u : AntiSolution h (realTransfer e s k) A E D)
    (v : AntiSolution h (realTransfer e' s' k') B E D') :
    (s*(I*k),e) = (s'*(I*k'),e') := by
  obtain ⟨Y,⟨top⟩⟩ := (upper_cap hh ha hb u v).exists
  have bot := mirror_cap top (ratio_real u v)
  have hi (z : ℂ) : IsUnit (B z).det := isUnit_iff_ne_zero.mpr (hb.det z)
  have hX : (ratio A B 0).det ≠ 0 := by
    simp [ratio,det_mul,ha.det,hb.det]
  apply read_real hX
  intro z
  have he := compare_inputs (R := Y) (h := (h : ℂ)) (A := A) (B := B)
    (J := fun w => (B w)⁻¹) (C := ratio A B)
    (P := fun w => harperMatrix E (half h 1) (project h w))
    (M := fun w => -realTransfer e s k w) (N := fun w => -realTransfer e' s' k' w)
    (fun w => mul_nonsing_inv _ (hi w))
    (fun w => by rw [ratio,mul_assoc,nonsing_inv_mul _ (hi w),mul_one])
    u.output v.output u.input v.input (entire_iff.mp (ratio_entire ha hb v)) top bot z
  simpa only [neg_mul,mul_neg,neg_inj] using he

end CriticalAMO.Monodromy.AntiRigidity
