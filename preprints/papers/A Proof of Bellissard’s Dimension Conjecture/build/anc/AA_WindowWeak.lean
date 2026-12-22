module

public import AA_GalerkinDifference
public import AA_AntiDecayWindow
public import AA_DominatedHolomorphic

/-! # Uniform majorants for testing the companion equation in a complex window -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open HalfShift AntiDecay HalfShift.Chart Set MeasureTheory
open scoped Real ComplexConjugate

variable {h τ δ M : ℝ} {b E : ℂ → ℂ} {ζ : ℂ} {u : Trial}

theorem weak_test {S : Set Params} {G : Params → Data} (hS : IsOpen S)
    (hh : 0 < h) (hu : u ∈ space h)
    (hl : ∀ z ∈ S, MemLp (G z) 2)
    (hd : ∀ x : ℝ, DifferentiableOn ℂ (fun z => G z x) S)
    (hb : ∀ z ∈ S, ∀ x : ℝ, ‖G z x‖ ≤ M) :
    DifferentiableOn ℂ (fun z => test (line u) (G z)) S := by
  have hi : Integrable (line u) := by
    obtain ⟨C,hu'⟩ := hu
    change Integrable (fun x : ℝ => u x)
    simpa only [pt_zero] using hu'.integrable (y := 0)
      (Icc_subset_uIcc ⟨by linarith,hh.le⟩)
  refine Dominated.integral_holomorphic (F := fun z x => conj (line u x) * G z x)
    hS (fun z hz => test_integrable (line_lp hh hu) (hl z hz))
    (fun x => (hd x).const_mul _) (hi.norm.mul_const M) ?_
  intro z hz x
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left (hb z hz x) (norm_nonneg _)

theorem window_coercive (hh : 0 < h) (ht : Side h τ) (hw : Window h δ ζ b E) :
    Coercive h (δ/8) (op h (AntiDecay.shift τ b) (AntiDecay.shift τ E)) := by
  refine ⟨hh,div_pos hw.1 (by norm_num),
    fun _ hu => difference_lp hh (hw.bounds hh (ht.abs_eq hh).le) hu,?_⟩
  rintro v ⟨C,hv⟩
  obtain ⟨ε,ha,hε⟩ := hw.2.2.2 _ (ht.abs_eq hh).le
  exact ha.coercive hv (by linarith [Real.pi_pos]) hw.1 hw.2.1 hw.2.2.1 hε

theorem op_majorant (hh : 0 < h) (ht : Side h τ) (hu : u ∈ space h) (M : ℝ) :
    ∃ B : ℝ, ∀ {ζ : ℂ} {b E : ℂ → ℂ}, Window h δ ζ b E → ‖ζ‖ ≤ M → ∀ x : ℝ,
      ‖op h (AntiDecay.shift τ b) (AntiDecay.shift τ E) u x‖ ≤ B := by
  obtain ⟨C,hu⟩ := hu
  refine ⟨C + (4+M)*C + (4+M)*C,?_⟩
  intro ζ b E hw hz x
  have ha := hw.bounds hh (ht.abs_eq hh).le
  have hb (t : ℝ) (hy : |t| ≤ h) : ‖u (pt x t)‖ ≤ C * Real.exp (-(3*π)*|x|) := by
    simpa only [pt_re] using hu.bound (pt x t) (by
      rw [pt_im]; exact Icc_subset_uIcc (abs_le.mp hy))
  have hn := hb (-h) (by rw [abs_neg,abs_of_pos hh])
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hn) (Real.exp_pos _)
  have h₀ : ‖u (pt x (-h))‖ ≤ C :=
    hn.trans (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) (abs_nonneg _))))
  have hp (t : ℝ) (hy : |t| ≤ h) (w : ℂ) (hw' : ‖w‖ ≤ (4+‖ζ‖)*Real.exp (2*π*|x|)) :
      ‖w * u (pt x t)‖ ≤ (4+M)*C := by
    rw [norm_mul]
    refine (mul_le_mul hw' (hb _ hy) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.exp_add]
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, abs_nonneg x]))).trans
        (mul_le_mul_of_nonneg_right (by linarith) hc)
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_add_le _ _).trans (add_le_add h₀
    (hp h (abs_of_pos hh).le _ (ha.line_b x)))) ?_
  simpa only [pt_zero] using hp 0 (by simpa using hh.le) _ (ha.line_E x)

theorem source_majorant (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    (hw : Window h δ ζ b E) (hz : ‖ζ‖ ≤ M) (j : Fin 2) (x : ℝ) :
    ‖forcing h τ b E j x‖ ≤ capCost*(4+M)^2/h := by
  have hc := capCost_pos
  have hn : envelope (x/h) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (abs_nonneg _))
  have h₁ := (hw.bounds hh (ht.abs_eq hh).le).forcing_sq hh hs ht j x
  refine le_of_sq_le_sq ((h₁.trans (mul_le_of_le_one_right (sq_nonneg _) hn)).trans ?_)
    (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith) _) hc.le) hh.le

end CriticalAMO.Galerkin
