module

public import AA_AntiDecayRegular

/-! # Growth of the ordinary frame on the two wider strips (R2) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix hiding diag
open SmoothCylinder hiding upper
open Filter GaussianEnd RealUpper Monodromy
open FrameSection (Vec)
open Tangent (Mat)
open scoped Topology Real Matrix.Norms.Elementwise ComplexConjugate

variable {h e k c : ℝ} {s z : ℂ} {W : ℂ → Mat}

def Wide (h : ℝ) (z : ℂ) : Prop := |z.re - (1+h)/2| ≤ 3*h/2

theorem point_wide {y : ℂ} (hy : |y.im| ≤ 3*h/2) : Wide h (point h y) := by
  simpa [Wide,sub_right_comm] using hy

theorem wide_exponent (hh : 0 < h) (hz : Wide h z) :
    |(exponent h z).re| ≤ 3*π*|z.im| := by
  rw [exponent_re,abs_div,abs_mul,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
    abs_of_pos hh,div_le_iff₀ hh]
  exact (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*π*|z.im|)).trans_eq (by ring)

theorem wide_bound {F : ℂ → Mat} (hh : 0 < h) (hz : Wide h z)
    (hc : ‖realFrame k F (phase z)‖ ≤ c) :
    ‖realFrame k (upper F h) z‖ ≤ c * Real.exp (3*π*|z.im|) := by
  have hd (i : Fin 2) : ‖(diag (gaussian h z)) i i‖ ≤ Real.exp (3*π*|z.im|) := by
    have ha := wide_exponent hh hz
    fin_cases i <;> simp [diag,gaussian,Complex.norm_exp,← Real.exp_neg]
    · exact (le_abs_self _).trans ha
    · exact (neg_le_abs _).trans ha
  have hc₀ := (norm_nonneg _).trans hc
  rw [frame_factor,Matrix.norm_le_iff (by positivity)]
  intro i j
  have hg := mul_le_mul ((Matrix.norm_apply_le_norm (realFrame k F (phase z))
    (i := i) (j := j)).trans hc) (hd j) (norm_nonneg _) hc₀
  fin_cases j <;> simpa [diag,Matrix.mul_apply,Fin.sum_univ_two,norm_mul] using hg

theorem norm_product (A B : Mat) : ‖A*B‖ ≤ 2*‖A‖*‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  have hb : ‖B.col j‖ ≤ ‖B‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => Matrix.norm_apply_le_norm B
  exact (norm_le_pi_norm (A *ᵥ B.col j) i).trans ((norm_apply _ _).trans
    (mul_le_mul_of_nonneg_left hb (by positivity)))

variable (p : Construction h e s k)

theorem wide_growth (hh : 0 < h) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → Wide h z →
      ‖p.D.F.E z‖ ≤ c * Real.exp (3*π*|z.im|) := by
  obtain ⟨c,Y,hc,hY⟩ := germ_bound p
  obtain ⟨S,hS⟩ := project_small hh p.D.pos
  refine ⟨c,max Y S,hc,fun z hz hcenter => ?_⟩
  obtain ⟨hy,hs⟩ := max_le_iff.mp hz
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at hy hs
    rw [p.D.top z (hS _ hs)]
    exact wide_bound hh hcenter (hY _ hy)
  · rw [abs_of_nonpos hn] at hy hs
    have h₁ := hS (conj z) (by rwa [Complex.conj_im])
    rw [Reflected.norm_project_conj] at h₁
    rw [p.D.bot z h₁,Reflected.mirror,Matrix.norm_map_eq _ _ Complex.norm_conj]
    have h₂ : Wide h (conj z) := by simpa [Wide] using hcenter
    simpa using wide_bound hh h₂ (hY _ (by rwa [Complex.conj_im]))

abbrev Ordinary (p : Construction h e s k) (W : ℂ → Mat) :=
  p.D.F.Ordinary (p.D.δ/2) (2*p.D.δ⁻¹) W

theorem ordinary_column (hh : 0 < h) (hw : Ordinary p W) (j : Fin 2) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → ‖(W (project h z)).col j‖ ≤ c := by
  obtain ⟨_,g,hg,-,he⟩ := (hw.whole j).finite
  let f := fun w => (W w).col j
  have hf : AnalyticAt ℂ f 0 := p.D.analytic_zero (hw.whole j).regular
  let c := ‖f 0‖ + ‖g 0‖ + 1
  have hf' : ‖f 0‖ < c := by unfold c; linarith [norm_nonneg (g 0)]
  have hg' : ‖g 0‖ < c := by unfold c; linarith [norm_nonneg (f 0)]
  have ha := (hf.continuousAt.norm.eventually_lt continuousAt_const hf').and
    (hg.continuousAt.norm.eventually_lt continuousAt_const hg')
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp (ha.and (eventually_nhdsWithin_iff.mp he))
  obtain ⟨Y,hY⟩ := project_small hh hε
  refine ⟨c,Y,(norm_nonneg _).trans_lt hf',fun z hz => ?_⟩
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at hz
    exact (hδ (y := project h z) (by simpa using hY _ hz)).1.1.le
  · rw [abs_of_nonpos hn] at hz
    have h₁ := hY (conj z) (by rwa [Complex.conj_im])
    rw [Reflected.norm_project_conj] at h₁
    obtain ⟨⟨-,hb⟩,hc⟩ := hδ (y := (project h z)⁻¹) (by simpa using h₁)
    have hx := hc (inv_ne_zero (project_ne _ _))
    rw [inv_inv] at hx
    exact (congrArg norm hx).trans_le hb.le

theorem ordinary_bound (hh : 0 < h) (hw : Ordinary p W) :
    ∃ c Y : ℝ, 0 < c ∧ ∀ z : ℂ, Y ≤ |z.im| → ‖W (project h z)‖ ≤ c := by
  obtain ⟨a,R,ha,hr⟩ := ordinary_column p hh hw 0
  obtain ⟨b,S,hb,hs⟩ := ordinary_column p hh hw 1
  refine ⟨max a b,max R S,lt_max_of_lt_left ha,fun z hz => ?_⟩
  obtain ⟨hy,hy'⟩ := max_le_iff.mp hz
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  apply (norm_le_pi_norm ((W (project h z)).col j) i).trans
  fin_cases j
  · exact (hr z hy).trans (le_max_left _ _)
  · exact (hs z hy').trans (le_max_right _ _)

def physical (W : ℂ → Mat) (l y : ℂ) :=
  shearBase l * (base k * p.D.F.lift W (point h y))

def column (W : ℂ → Mat) (l : ℂ) (A : Mat) (j : Fin 2) (y : ℂ) :=
  (physical p W l y * A) 0 j

theorem physical_entire (hw : Ordinary p W) (l : ℂ) :
    Differentiable ℂ (physical p W l) :=
  entire_mul (differentiable_const _) (entire_mul (differentiable_const _)
    ((hw.lifted_entire p.N).comp (show Differentiable ℂ (point h) by unfold point; fun_prop)))

theorem column_entire (hw : Ordinary p W) (l : ℂ) (A : Mat) (j : Fin 2) :
    Differentiable ℂ (column p W l A j) :=
  entire_iff.mp (entire_mul (physical_entire p hw l) (differentiable_const A)) 0 j

theorem physical_det (hw : Ordinary p W) (l y : ℂ) :
    (physical p W l y).det ≠ 0 := by
  simpa [physical,det_mul,hw.lifted_det] using (base_unit k).ne_zero

theorem physical_shift (W : ℂ → Mat) (l y : ℂ) :
    physical p W l (y + HalfShift.pt 0 (-h)) =
      -system e s k l h y * physical p W l y := by
  simp only [physical,point_prev,SmoothCylinder.Frame.Ordinary.lifted_shift p.N,
    system,mul_neg,neg_mul,neg_neg,← mul_assoc]
  rw [mul_assoc (shearBase l) (base k),base_transfer]
  simp only [mul_assoc,shear_cancel,one_mul]

theorem column_growth (hh : 0 < h) (hw : Ordinary p W) (l : ℂ) (A : Mat) (j : Fin 2) :
    Growth h (column p W l A j) := by
  obtain ⟨a,R,ha,hr⟩ := wide_growth p hh
  obtain ⟨b,S,hb,hs⟩ := ordinary_bound p hh hw
  let L := shearBase l * base k
  let c := 2*‖L‖*(2*a*(2*b*‖A‖))
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨c+1,max R S,by positivity,fun y hy hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
  have hL := hr _ (by rwa [point_im]) (point_wide hz)
  rw [point_im] at hL
  have hW := hs (point h y) (by rwa [point_im])
  have hB := (norm_product _ A).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW (by norm_num)) (norm_nonneg _))
  have hG := (norm_product _ _).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hL (by norm_num)) hB (norm_nonneg _) (by positivity))
  have hu : physical p W l y * A =
      L * (p.D.F.E (point h y) * (W (project h (point h y)) * A)) := by
    simp only [physical,L,SmoothCylinder.Frame.lift,mul_assoc]
  rw [column,hu]
  apply (Matrix.norm_apply_le_norm _).trans
  apply (norm_product _ _).trans
  apply (mul_le_mul_of_nonneg_left hG (by positivity)).trans
  calc
    _ = c * Real.exp (3*π*|y.re|) := by unfold c; ring
    _ ≤ _ := mul_le_mul (by linarith)
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith [Real.pi_pos])
        (abs_nonneg _))) (Real.exp_pos _).le (by positivity)

end CriticalAMO.AntiDecay
