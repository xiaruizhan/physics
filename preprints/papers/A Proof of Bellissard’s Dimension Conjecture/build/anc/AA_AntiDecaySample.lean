module

public import AA_AntiDecayRecovery

/-! # Uniform bounds in the two interpolation substrips (R6–R7) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix HalfShift HalfShift.Chart Monodromy RealUpper Filter
open scoped Real Matrix.Norms.Elementwise Topology

variable {h τ δ K : ℝ} {z ζ : ℂ} {b E : ℂ → ℂ}

theorem pole_sample (hh : 0 < h) (hl : h/4 ≤ |z.im|) (hu : |z.im| ≤ 3*h/2) :
    ‖pole h z‖ ≤ poleCost/h := by
  have hn := hl.trans (Complex.abs_im_le_norm z)
  rw [pole_norm]
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (z.re/h)))
  apply (div_le_div₀ (by positivity) ((mul_le_of_le_one_right (Real.exp_pos _).le he).trans
    (Real.exp_le_exp.mpr (pole_width hh hu))) (by positivity) hn).trans_eq
  unfold poleCost
  ring

theorem Side.clearance (ht : Side h τ) (hh : 0 < h) (hz : |z.im-τ| ≤ h/4) :
    h/4 ≤ |z.im| ∧ h/4 ≤ |(z - pt 0 (2*τ)).im| := by
  rw [Complex.sub_im,pt_im]
  rw [abs_le] at hz
  rcases ht with rfl|rfl
  · rw [abs_of_nonpos (by linarith : z.im ≤ 0),
      abs_of_nonneg (show 0 ≤ z.im - 2 * -(h/2) by linarith)]
    constructor <;> linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ z.im),
    abs_of_nonpos (show z.im - 2 * (h/2) ≤ 0 by linarith)]
  constructor <;> linarith

theorem CoeffBound.polar_sample (a : CoeffBound τ b E K) (hh : 0 < h)
    (ht : Side h τ) (hz : |z.im-τ| ≤ h/4) (j : Fin 2) :
    ‖polarPart h τ b E j z‖ ≤ 2*poleCost*K/h := by
  obtain ⟨hl,hl'⟩ := ht.clearance hh hz
  obtain ⟨hu,hu'⟩ := ht.width (z := z) (by linarith)
  have h₀ : ‖(![1,0] : FrameSection.Vec) j‖ ≤ K := by
    fin_cases j <;> simp
    exacts [a.one,zero_le_one.trans a.one]
  have hn := div_nonneg poleCost_pos.le hh.le
  rw [polarPart]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (pole_sample hh hl hu) h₀ (norm_nonneg _) hn)
    (mul_le_mul (pole_sample hh hl' hu') (a.residue_le j) (norm_nonneg _) hn)).trans_eq
      (by ring)

theorem harper_polar_sample (hh : 0 < h) (ht : Side h τ) (hz : |z.im-τ| ≤ h/4)
    (j : Fin 2) (ζ : ℂ) :
    ‖polarPart h τ (fun _ => 1) (Harper.diagonal h ζ) j z‖ ≤
      (4*poleCost/h)*(1+‖ζ‖) :=
  ((harper_coeff_bound h τ ζ).polar_sample hh ht hz j).trans_eq (by ring)

theorem window_polar_sample (w : Window h δ ζ b E) (hh : 0 < h)
    (ht : Side h τ) (hz : |z.im-τ| ≤ h/4) (j : Fin 2) :
    ‖polarPart h τ b E j z‖ ≤ (8*poleCost/h)*(1+‖ζ‖) := by
  apply ((w.bounds hh (ht.abs_eq hh).le).polar_sample hh ht hz j).trans
  have hp := poleCost_pos
  field_simp
  linarith [norm_nonneg ζ]

variable {A D₀ : Laurent} {m M : ℝ}

theorem denom_lower (ha : Separated A m) (hh : 0 < h) (hs : A.size * (2*π*h) ≤ m)
    (hl : -h ≤ z.im) (hr : z.im ≤ h/2) :
    m * HalfShift.potential (2*π) z.re ≤ ‖A.val h (z + pt 0 h)‖ := by
  let t := max (-(h/2)) z.im
  have ht : |t| ≤ h/2 := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) hr⟩
  have hz : (z - pt 0 t).im ∈ Set.uIcc 0 (-(h/2)) := by
    rw [Set.uIcc_of_ge (by linarith : -(h/2) ≤ 0),Set.mem_Icc,Complex.sub_im,pt_im]
    unfold t
    rcases le_total (-(h/2)) z.im with h₁|h₁
    · rw [max_eq_right h₁]; constructor <;> linarith
    rw [max_eq_left h₁]; constructor <;> linarith
  simpa [prev] using ha.denom ht hs hz

theorem gauge_bound (ha : Separated A m) (hd : D₀.size ≤ M) (hh : 0 < h)
    (hs : A.size * (2*π*h) ≤ m) (hl : -h ≤ z.im) (hr : z.im ≤ h/2) :
    ‖gauge A D₀ h z‖ ≤ max 1 (max (M/m) (1/m)) := by
  have hn := denom_lower ha hh hs hl hr
  have hm := ha.pos
  have hM := D₀.size_nonneg.trans hd
  have hv := (show (1:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) z.re)
  have hv₀ : 0 < HalfShift.potential (2*π) z.re := zero_lt_one.trans_le hv
  have hu : m ≤ ‖A.val h (z + pt 0 h)‖ := (le_mul_of_one_le_right hm.le hv).trans hn
  have hx := (D₀.norm_val_le h (z + pt 0 h)).trans
    (mul_le_mul_of_nonneg_right hd ((show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower _ _)))
  rw [Complex.add_re,pt_re,add_zero] at hx
  have h₁ : ‖D₀.val h (z + pt 0 h)‖/‖A.val h (z + pt 0 h)‖ ≤ M/m :=
    (div_le_div₀ (by positivity) hx (by positivity) hn).trans_eq
      (mul_div_mul_right _ _ hv₀.ne')
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gauge]
  · exact Or.inr (Or.inl h₁)
  exact Or.inr (Or.inr (by simpa using one_div_le_one_div_of_le hm hu))

theorem gaugeInv_bound (ha : A.size ≤ M) (hd : D₀.size ≤ M) (h : ℝ) :
    ‖gaugeInv A D₀ h 0‖ ≤ max 1 (2*M) := by
  have hx (Q : Laurent) (hq : Q.size ≤ M) :
      ‖Q.val h (pt 0 h)‖ ≤ 2*M := by
    have h₁ := Q.norm_val_le h (pt 0 h)
    simp [HalfShift.potential] at h₁
    linarith
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gaugeInv]
  · exact Or.inr (hx _ hd)
  exact Or.inr (hx _ ha)

def reconstructionCost (l : ℂ) (m M : ℝ) : ℝ :=
  1 + 16*(Real.exp π / π)*‖shearBase (-l)‖*max 1 (max (M/m) (1/m))*
    max 1 (2*M)*‖shearBase l‖

theorem reconstructionCost_pos (l : ℂ) (m M : ℝ) : 0 < reconstructionCost l m M := by
  unfold reconstructionCost
  positivity

theorem reconstruct_bound (ha : Separated A m) (hu : A.size ≤ M) (hd : D₀.size ≤ M)
    (hh : 0 < h) (hs : A.size * (2*π*h) ≤ m)
    (hz : |z.re| ≤ h) (hy : |z.im - -(h/2)| ≤ h/4) (l : ℂ) (f : Fin 2 → ℂ → ℂ) :
    ‖reconstruct h l A D₀ f z‖ ≤ reconstructionCost l m M * (h * ‖rows h f z‖) := by
  rw [abs_le] at hy
  have hg := gauge_bound ha hd hh hs (z := z) (by linarith) (by linarith)
  have hi := gaugeInv_bound hu hd h
  unfold reconstruct reconstructionCost
  rw [norm_smul,add_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  apply (mul_le_mul (divisor_bound hh hz) (norm_product _ _) (norm_nonneg _) (by positivity)).trans
  calc
    _ ≤ (Real.exp π / π * h) *
        (2 * (2 * (2 * (2 * ‖shearBase (-l)‖ * max 1 (max (M/m) (1/m))) *
        ‖rows h f z‖) * max 1 (2*M)) * ‖shearBase l‖) := by
      gcongr
      apply (norm_product _ _).trans
      gcongr
      apply (norm_product _ _).trans
      gcongr
      apply (norm_product _ _).trans
      gcongr
    _ = _ := by ring

theorem rows_bound {f : Fin 2 → ℂ → ℂ} {R : ℝ} (hh : 0 < h)
    (h₀ : ∀ j, h * ‖f j z‖ ≤ R) (h₁ : ∀ j, h * ‖f j (z + pt 0 h)‖ ≤ R) :
    h * ‖rows h f z‖ ≤ R := by
  have hr := (mul_nonneg hh.le (norm_nonneg _)).trans (h₀ 0)
  rw [mul_comm,← le_div_iff₀ hh,Matrix.norm_le_iff (by positivity)]
  intro i j
  rw [le_div_iff₀ hh,mul_comm]
  fin_cases i
  · exact h₀ j
  exact h₁ j

/-- On one complex neighborhood the R1 window, the small-frequency
cutoff, and the R7 cost can all be fixed before choosing the parameters.
The input rows need not come from any ordinary frame. -/
theorem sample_neighborhood {l : ℂ} {v : Params} (hw : -4 < v.1.re)
    (ha : (upper l v).a ≠ 0) (hb : (upper l v).b ≠ 0)
    (hu : ∀ x : ℝ, (upper l v).val 0 x ≠ 0) :
    ∃ δ H C : ℝ, 0 < δ ∧ 0 < H ∧ H < 1/8 ∧ 0 < C ∧ ∀ᶠ w in 𝓝 v,
      ∀ h : ℝ, 0 < h → h ≤ H →
        Window h δ w.1 (ratio (upper l w) h 0) (companion (upper l w) (lower l w) h 0 w.1) ∧
        ∀ z : ℂ, |z.re| ≤ h → |z.im - -(h/2)| ≤ h/4 → ∀ f : Fin 2 → ℂ → ℂ,
          ‖reconstruct h l (upper l w) (lower l w) f z‖ ≤ C * (h * ‖rows h f z‖) := by
  obtain ⟨δ,H,hδ,hH,hnb⟩ := window_neighborhood hw ha hb hu
  obtain ⟨m,M,hm,hM,hc⟩ := chart_neighborhood ha hb hu
  refine ⟨δ,min (1/16) (min H (m/(M*(2*π)))),reconstructionCost l m M,
    hδ,by positivity,(min_le_left _ _).trans_lt (by norm_num),reconstructionCost_pos _ _ _,?_⟩
  filter_upwards [hnb,hc] with w hw' hc'
  intro h hh hcut
  obtain ⟨_,hH',hm'⟩ := (show h ≤ 1/16 ∧ h ≤ H ∧ h ≤ m/(M*(2*π)) by
    simpa only [le_min_iff] using hcut)
  have hs : (upper l w).size * (2*π*h) ≤ m := by
    apply (mul_le_mul_of_nonneg_right hc'.2.1 (by positivity : 0 ≤ 2*π*h)).trans
    rw [← mul_assoc,mul_comm _ h]
    exact (le_div_iff₀ (by positivity)).mp hm'
  exact ⟨hw' h hH',fun _ hz hy => reconstruct_bound hc'.1 hc'.2.1 hc'.2.2 hh hs hz hy l⟩

end CriticalAMO.AntiDecay
