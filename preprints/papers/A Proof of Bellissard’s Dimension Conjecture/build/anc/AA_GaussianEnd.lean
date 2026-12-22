module

public import AA_LaurentEnd

/-! # Upper-end solutions on the logarithmic cover (§13.2)

For ξ = exp(2πiz), put U(z) = F(ξ) diag(G(z), G(z)⁻¹).  The shift
by h recovers the input transfer matrix and the unit shift gives the
prescribed diagonal twist in T = exp(2πiz/h).  The upper half-plane
is uniform in Re z, but may depend on the parameters and frequency.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.GaussianEnd
open Filter Matrix Cohomology LaurentEnd MeasureTheory
open Tangent (Mat)
open scoped Topology Real

def phase (z : ℂ) : ℂ := Complex.exp (2 * π * z * Complex.I)

def exponent (h : ℝ) (z : ℂ) : ℂ :=
  π * Complex.I * (z - (1 + h)/2)^2 / h

def gaussian (h : ℝ) (z : ℂ) : ℂ := Complex.exp (exponent h z)

def diag (a : ℂ) : Mat := !![a,0;0,a⁻¹]

def upper (F : ℂ → Mat) (h : ℝ) (z : ℂ) : Mat :=
  F (phase z) * diag (gaussian h z)

variable {h : ℝ} {e s t z : ℂ} {F : ℂ → Mat}

theorem phase_ne (z : ℂ) : phase z ≠ 0 := Complex.exp_ne_zero _

theorem phase_add (h : ℝ) (z : ℂ) : phase (z+h) = rotation h * phase z := by
  simp only [phase, rotation, Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← Complex.exp_add]
  congr 1
  ring

theorem phase_unit (z : ℂ) : phase (z+1) = phase z := by
  simp only [phase, mul_add, mul_one, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]

theorem gaussian_ne (h : ℝ) (z : ℂ) : gaussian h z ≠ 0 := Complex.exp_ne_zero _

private theorem gaussian_step {w a : ℂ}
    (hE : exponent h w = exponent h z + (2 * π * a * Complex.I - π * Complex.I)) :
    gaussian h w = gaussian h z * (-phase a) := by
  rw [gaussian, hE, Complex.exp_add, Complex.exp_sub, Complex.exp_pi_mul_I]
  simp [phase, gaussian, div_eq_mul_inv]

theorem gaussian_add (hh : h ≠ 0) (z : ℂ) :
    gaussian h (z+h) = gaussian h z * (-phase z) := by
  apply gaussian_step
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  unfold exponent
  field_simp
  ring

theorem gaussian_unit (hh : h ≠ 0) (z : ℂ) :
    gaussian h (z+1) = gaussian h z * (-phase (z/h)) := by
  apply gaussian_step
  have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  unfold exponent
  field_simp
  ring

theorem diag_mul (a b : ℂ) : diag (a*b) = diag a * diag b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem det_diag {a : ℂ} (ha : a ≠ 0) : (diag a).det = 1 := by
  simp [diag, det_fin_two, ha]

/-- The unit shift holds on the whole cover for any representative of F. -/
theorem upper_unit (F : ℂ → Mat) (hh : h ≠ 0) (z : ℂ) :
    upper F h (z+1) = upper F h z * !![-phase (z/h),0;0,-1/phase (z/h)] := by
  rw [upper, phase_unit, gaussian_unit hh, diag_mul, ← Matrix.mul_assoc]
  simp [upper, diag, div_eq_mul_inv]

theorem upper_add (hh : h ≠ 0)
    (he : transfer e s t (phase z) * F (phase z) =
      F (rotation h * phase z) * !![-phase z,0;0,-1/phase z]) :
    upper F h (z+h) = transfer e s t (phase z) * upper F h z := by
  rw [upper, upper, phase_add, gaussian_add hh, mul_comm (gaussian h z),
    diag_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he]
  simp [diag, div_eq_mul_inv]

theorem norm_phase (z : ℂ) : ‖phase z‖ = Real.exp (-(2 * π * z.im)) := by
  simp [phase, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

theorem phase_tendsto : Tendsto phase (comap Complex.im atTop) (𝓝[≠] (0 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,
    Eventually.of_forall fun z => phase_ne z⟩
  simp only [norm_phase]
  exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (Tendsto.const_mul_atTop (mul_pos two_pos Real.pi_pos) tendsto_comap))

theorem analytic_upper (h : ℝ)
    (hF : ∀ i j, AnalyticAt ℂ (fun ξ => F ξ i j) (phase z))
    (i j : Fin 2) : AnalyticAt ℂ (fun w => upper F h w i j) z := by
  have hp : AnalyticAt ℂ phase z := by
    unfold phase
    apply AnalyticAt.cexp'
    fun_prop
  have hg : AnalyticAt ℂ (gaussian h) z := by
    unfold gaussian exponent
    apply AnalyticAt.cexp'
    fun_prop
  have hf (k) := (hF i k).fun_comp hp
  fin_cases j <;> simp [upper, Matrix.mul_apply, Fin.sum_univ_two, diag]
  · exact (hf 0).mul hg
  · exact (hf 1).mul (hg.inv (gaussian_ne h z))

/-- Holomorphic fundamental solution and its two translation laws.  Both
shifts preserve the half-plane since h is real. -/
structure OnUpper (e s t : ℂ) (h R : ℝ) (U : ℂ → Mat) : Prop where
  analytic : ∀ z : ℂ, R ≤ z.im → ∀ i j, AnalyticAt ℂ (fun w => U w i j) z
  det : ∀ z : ℂ, R ≤ z.im → (U z).det = -1
  input : ∀ z : ℂ, R ≤ z.im → U (z+h) = transfer e s t (phase z) * U z
  twist : ∀ z : ℂ, R ≤ z.im →
    U (z+1) = U z * !![-phase (z/h),0;0,-1/phase (z/h)]

theorem upper_of_normalized (hh : h ≠ 0) (hf : IsNormalized e s t (rotation h) F) :
    ∃ R, OnUpper e s t h R (upper F h) := by
  have ha : ∀ᶠ ξ in 𝓝 (0 : ℂ), ∀ i j, AnalyticAt ℂ (fun w => F w i j) ξ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hf.analytic i j).eventually_analyticAt
  have he := phase_tendsto.eventually
    (((ha.and hf.det).filter_mono nhdsWithin_le_nhds).and hf.equation)
  obtain ⟨R, hR⟩ := eventually_atTop.mp (eventually_comap.mp he)
  refine ⟨R, fun z hz => analytic_upper h (hR _ hz z rfl).1.1, ?_,
    fun z hz => upper_add hh (hR _ hz z rfl).2, fun z _ => upper_unit F hh z⟩
  intro z hz
  rw [upper, det_mul, (hR _ hz z rfl).1.2, det_diag (gaussian_ne h z), mul_one]

/-- The frequency condition used in the holomorphic gauge already excludes
the singular denominator h = 0 of the Gaussian. -/
theorem upper_solution (hs : Gauss.SmallDivisor h)
    (hM : e*s*t + (1-t^2)*(s^2-1) = 0) :
    ∃ F R, IsNormalized e s t (rotation h) F ∧ OnUpper e s t h R (upper F h) := by
  have hh : h ≠ 0 := by
    intro hz
    have hn := nonresonant hs (n := 1) one_pos
    simp [hz, rotation] at hn
  obtain ⟨F, hf⟩ := normalized_frame hs hM
  obtain ⟨R, hR⟩ := upper_of_normalized hh hf
  exact ⟨F, R, hf, hR⟩

theorem ae_upper_solution_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ, ∀ e s t : ℂ,
    e*s*t + (1-t^2)*(s^2-1) = 0 →
    let h := Gauss.step^[i] x
    ∃ F R, IsNormalized e s t (rotation h) F ∧ OnUpper e s t h R (upper F h) :=
  Gauss.ae_smallDivisor_tails.mono fun _ hx i _ _ _ => upper_solution (hx i)

end CriticalAMO.GaussianEnd
