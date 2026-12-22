module

public import AA_AntiDecayTail
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # A frequency-uniform L² bound for the right side of R5

Use the real-line width h of the translated Gaussian poles. Absorbing
the Laurent growth into a single exponential envelope gives the exact
h scaling, without evaluating any Gaussian integral.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open HalfShift MeasureTheory
open FrameSection (Vec)
open scoped Real

variable {h τ K : ℝ} {b E : ℂ → ℂ} {j : Fin 2}

structure CoeffBound (τ : ℝ) (b E : ℂ → ℂ) (K : ℝ) : Prop where
  one : 1 ≤ K
  base_b : ‖b 0‖ ≤ K
  base_E : ‖E 0‖ ≤ K
  line_b : ∀ x : ℝ, ‖shift τ b x‖ ≤ K * Real.exp (2*π*|x|)
  line_E : ∀ x : ℝ, ‖shift τ E x‖ ≤ K * Real.exp (2*π*|x|)
  meas_b : Measurable (fun x : ℝ => shift τ b x)
  meas_E : Measurable (fun x : ℝ => shift τ E x)

theorem CoeffBound.residue_le (a : CoeffBound τ b E K) (j : Fin 2) :
    ‖residue τ b E j‖ ≤ K := by
  unfold residue
  split
  · fin_cases j <;> simp
    exacts [a.base_E,a.base_b]
  fin_cases j <;> simp
  · exact zero_le_one.trans a.one
  · exact a.one

theorem CoeffBound.forcing_measurable (a : CoeffBound τ b E K) (h : ℝ) (j : Fin 2) :
    Measurable (forcing h τ b E j) := by
  have hS : Measurable (shift τ (polarPart h τ b E j)) := by
    unfold shift polarPart pole
    fun_prop
  have hb := a.meas_b
  have he := a.meas_E
  unfold forcing Chart.difference pt
  fun_prop

def poleCost := 4 * Real.exp (9/4)

theorem CoeffBound.polar_bound (a : CoeffBound τ b E K) (hh : 0 < h)
    {y : ℂ} (hy : h/2 ≤ |y.im|) (hy' : |y.im| ≤ 3*h/2)
    (hq : h/2 ≤ |y.im-2*τ|) (hq' : |y.im-2*τ| ≤ 3*h/2) (j : Fin 2) :
    ‖polarPart h τ b E j y‖ ≤ poleCost*K/h * Real.exp (-(y.re/h)^2) := by
  have h₁ : ‖(![1,0] : Vec) j‖ ≤ K := by
    fin_cases j <;> simp
    · exact a.one
    · exact zero_le_one.trans a.one
  have h₂ := pole_line hh hy hy'
  have h₃ := pole_line (z := y - pt 0 (2*τ)) hh (by simpa using hq) (by simpa using hq')
  simp only [Complex.sub_re,pt_re,sub_zero] at h₃
  rw [polarPart]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  apply (add_le_add (mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity))
    (mul_le_mul h₃ (a.residue_le j) (norm_nonneg _) (by positivity))).trans_eq
  unfold poleCost
  ring

theorem CoeffBound.line_polar (a : CoeffBound τ b E K) (hh : 0 < h) (ht : Side h τ)
    (x t : ℝ) (hd : t = -h ∨ t = 0 ∨ t = h) (j : Fin 2) :
    ‖shift τ (polarPart h τ b E j) (pt x t)‖ ≤ poleCost*K/h * Real.exp (-(x/h)^2) := by
  have hc : h/2 ≤ |t+τ| ∧ |t+τ| ≤ 3*h/2 ∧
      h/2 ≤ |t+τ-2*τ| ∧ |t+τ-2*τ| ≤ 3*h/2 := by
    rcases ht with rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
      simp only [le_abs,abs_le] <;> constructor
    all_goals first | (left; linarith) | (right; linarith) |
      (refine ⟨⟨by linarith,by linarith⟩,?_,by linarith,by linarith⟩
       first | (left;linarith) | (right;linarith))
  simpa [shift] using a.polar_bound (y := pt x t + pt 0 τ) hh
    (by simpa using hc.1) (by simpa using hc.2.1)
    (by simpa using hc.2.2.1) (by simpa using hc.2.2.2) j

theorem CoeffBound.forcing_gaussian (a : CoeffBound τ b E K) (hh : 0 < h) (ht : Side h τ)
    (j : Fin 2) (x : ℝ) :
    ‖forcing h τ b E j x‖ ≤ (3*poleCost*K^2/h) * Real.exp (2*π*|x| - (x/h)^2) := by
  let T := K * Real.exp (2*π*|x|)
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le a.one (Real.one_le_exp (by positivity))
  have h₁ := a.line_polar hh ht x (-h) (.inl rfl) j
  have h₂ := a.line_polar hh ht x h (.inr (.inr rfl)) j
  have h₃ := a.line_polar hh ht x 0 (.inr (.inl rfl)) j
  rw [pt_zero] at h₃
  rw [forcing,norm_neg,Chart.difference]
  apply ((norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)).trans
  rw [norm_mul,norm_mul]
  have hc : 0 ≤ K * Real.exp (2*π*|x|) := zero_le_one.trans hT
  have hx := (le_mul_of_one_le_left (norm_nonneg _) hT).trans
    (mul_le_mul_of_nonneg_left h₁ hc)
  apply (add_le_add (add_le_add hx (mul_le_mul (a.line_b x) h₂ (norm_nonneg _) hc))
    (mul_le_mul (a.line_E x) h₃ (norm_nonneg _) hc)).trans_eq
  rw [sub_eq_add_neg, Real.exp_add]
  ring

def envelope (x : ℝ) := Real.exp (-2*|x|)
def capCost := 3*poleCost*Real.exp (((2*π + 1)/2)^2)
def forcingCost := capCost * (1+|∫ x, envelope x|)

theorem poleCost_pos : 0 < poleCost := by unfold poleCost; positivity
theorem capCost_pos : 0 < capCost := by unfold capCost poleCost; positivity
theorem forcingCost_pos : 0 < forcingCost := by
  unfold forcingCost
  exact mul_pos capCost_pos (by positivity)

theorem gaussian_envelope (hh : 0 < h) (hs : h < 1/8) (x : ℝ) :
    Real.exp (2*π*|x| - (x/h)^2) ≤
      Real.exp (((2*π + 1)/2)^2) * Real.exp (-|x/h|) := by
  rw [← Real.exp_add,Real.exp_le_exp]
  have hx : |x| ≤ |x/h| := by
    rw [abs_div,abs_of_pos hh,le_div_iff₀ hh]
    exact mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  have hy := mul_le_mul_of_nonneg_left hx (show 0 ≤ 2*π by positivity)
  linarith only [hy,sq_nonneg (|x/h| - (2*π+1)/2),sq_abs (x/h)]

theorem CoeffBound.forcing_sq (a : CoeffBound τ b E K) (hh : 0 < h) (hs : h < 1/8)
    (ht : Side h τ) (j : Fin 2) (x : ℝ) :
    ‖forcing h τ b E j x‖^2 ≤ (capCost*K^2/h)^2 * envelope (x/h) := by
  have hv := poleCost_pos
  have hu := (a.forcing_gaussian hh ht j x).trans
    (mul_le_mul_of_nonneg_left (gaussian_envelope hh hs x) (by positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans_eq
  have ht' : envelope (x/h) = Real.exp (-|x/h|) * Real.exp (-|x/h|) := by
    rw [envelope,← Real.exp_add]
    congr 1
    ring
  rw [ht',capCost]
  ring

theorem CoeffBound.forcing_L2 (a : CoeffBound τ b E K) (hh : 0 < h) (hs : h < 1/8)
    (ht : Side h τ) (j : Fin 2) :
    let g := forcing h τ b E j
    MemLp g 2 ∧ h * (∫ x : ℝ, ‖g x‖^2) ≤ (forcingCost*K^2)^2 := by
  have hi : Integrable envelope := integrable_exp_abs (by norm_num : (0 : ℝ) < 2)
  have hI := (hi.comp_div hh.ne').const_mul ((capCost*K^2/h)^2)
  have hm := a.forcing_measurable h j
  have hsq : Integrable (fun x : ℝ => ‖forcing h τ b E j x‖^2) := by
    apply hI.mono' (by fun_prop)
    exact ae_of_all _ fun x => by simpa using a.forcing_sq hh hs ht j x
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr hsq,?_⟩
  have hx := integral_mono hsq hI (a.forcing_sq hh hs ht j)
  rw [integral_const_mul,Measure.integral_comp_div,abs_of_pos hh,smul_eq_mul] at hx
  apply (mul_le_mul_of_nonneg_left hx hh.le).trans
  let I := ∫ x : ℝ, envelope x
  have hb : I ≤ (1+|I|)^2 := by nlinarith [le_abs_self I,abs_nonneg I]
  calc
    _ = (capCost*K^2)^2 * I := by unfold I; field_simp
    _ ≤ (capCost*K^2)^2 * (1+|I|)^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by unfold forcingCost I; ring

theorem harper_coeff_bound (h τ : ℝ) (ζ : ℂ) :
    CoeffBound τ (fun _ => 1) (Harper.diagonal h ζ) (2 * (1+‖ζ‖)) := by
  have hE (τ x : ℝ) :
      ‖shift τ (Harper.diagonal h ζ) x‖ ≤ 2 * (1+‖ζ‖) * Real.exp (2*π*|x|) := by
    apply (Harper.coeff_norm h τ ζ x).trans
    have hx := potential_upper (by positivity : 0 ≤ 2*π) x
    have hn := mul_le_mul_of_nonneg_left
      (Real.one_le_exp (by positivity : 0 ≤ 2*π*|x|)) (norm_nonneg ζ)
    linarith [norm_nonneg ζ]
  refine ⟨by linarith [norm_nonneg ζ],by simp; linarith [norm_nonneg ζ],
    by simpa [shift] using hE 0 0,?_,hE τ,by unfold shift; fun_prop,?_⟩
  · intro x
    rw [shift,norm_one]
    exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg ζ])
      (Real.one_le_exp (by positivity))
  exact ((Harper.differentiable_coeff h τ ζ).continuous.comp Complex.continuous_ofReal).measurable

theorem harper_forcing :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < 1/8 → ∀ τ, Side h τ →
      ∀ (j : Fin 2) (ζ : ℂ),
        let g := forcing h τ (fun _ => 1) (Harper.diagonal h ζ) j
        MemLp g 2 ∧ h * (∫ x : ℝ, ‖g x‖^2) ≤ (C*(1+‖ζ‖)^2)^2 := by
  refine ⟨4*forcingCost,mul_pos (by norm_num) forcingCost_pos,fun h hh hs τ ht j ζ => ?_⟩
  obtain ⟨hm,hb⟩ := (harper_coeff_bound h τ ζ).forcing_L2 hh hs ht j
  exact ⟨hm,hb.trans_eq (by ring)⟩

end CriticalAMO.AntiDecay
