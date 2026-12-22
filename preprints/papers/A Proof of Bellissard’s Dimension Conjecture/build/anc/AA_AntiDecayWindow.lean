module

public import AA_AntiDecayForcing
public import AA_AntiDecayCompanion

/-! # Regularization and forcing bounds throughout a fixed chart

The same R1 approximation window controls the forcing, the denominators
and the ordinary real solutions used as interpolation data.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Filter HalfShift HalfShift.Chart MeasureTheory Monodromy RealUpper
open Complex (I)
open scoped Real Topology

variable {h τ ε δ e k : ℝ} {ζ s l : ℂ} {b E : ℂ → ℂ} {A D₀ : Laurent}

def Window (h δ : ℝ) (ζ : ℂ) (b E : ℂ → ℂ) : Prop :=
  0 < δ ∧ δ ≤ 4 ∧ -4 + δ ≤ ζ.re ∧
    ∀ τ : ℝ, |τ| ≤ h/2 → ∃ ε : ℝ,
      Approx h τ ζ (shift τ b) (shift τ E) ε ∧ ε + 2*π*h ≤ δ/8

theorem approx_size (a : Approx h τ ζ (shift τ b) (shift τ E) ε)
    (hε : ε ≤ 1) (x : ℝ) :
    ‖shift τ b x‖ ≤ (4 + ‖ζ‖)*Real.exp (2*π*|x|) ∧
    ‖shift τ E x‖ ≤ (4 + ‖ζ‖)*Real.exp (2*π*|x|) := by
  have hx := Real.one_le_exp (by positivity : 0 ≤ 2*π*|x|)
  have hn := mul_le_mul_of_nonneg_left hx (norm_nonneg ζ)
  constructor
  · have hw := (norm_add_le (shift τ b x - 1) 1).trans
      (add_le_add (a.near_one x (by simp)) (norm_one (α := ℂ)).le)
    rw [sub_add_cancel] at hw
    linarith [norm_nonneg ζ]
  have hw := (norm_add_le (shift τ E x - Harper.coeff h τ ζ x) _).trans
    (add_le_add (a.error x) (Harper.coeff_norm h τ ζ x))
  rw [sub_add_cancel] at hw
  have hv := (show (0:ℝ) ≤ 2 by norm_num).trans (potential_lower (2*π) x)
  linarith [mul_le_of_le_one_left hv hε, potential_upper (by positivity : 0 ≤ 2*π) x]

theorem Window.small (w : Window h δ ζ b E) (hh : 0 < h) (hτ : |τ| ≤ h/2) :
    ∃ ε : ℝ, Approx h τ ζ (shift τ b) (shift τ E) ε ∧ ε < 1 := by
  obtain ⟨ε,ha,hε⟩ := w.2.2.2 τ hτ
  exact ⟨ε,ha,by linarith [w.2.1,show 0 < 2*π*h by positivity]⟩

theorem Window.bounds (w : Window h δ ζ b E) (hh : 0 < h) (hτ : |τ| ≤ h/2) :
    CoeffBound τ b E (4 + ‖ζ‖) := by
  obtain ⟨ε,ha,hε⟩ := w.small hh hτ
  obtain ⟨ε₀,ha₀,hε₀⟩ := w.small hh (τ := 0) (by rw [abs_zero]; positivity)
  have hb := approx_size ha₀ hε₀.le 0
  simp [shift] at hb
  have hc : Continuous (fun x : ℝ => shift τ b x) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (ha.holo (x:ℂ) (by simp)).continuousAt.comp Complex.continuous_ofReal.continuousAt
  exact ⟨by linarith [norm_nonneg ζ],hb.1,hb.2,fun x => (approx_size ha hε.le x).1,
    fun x => (approx_size ha hε.le x).2,hc.measurable,ha.cont.measurable⟩

theorem window_forcing :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → h < 1/8 → ∀ τ, Side h τ →
      ∀ (j : Fin 2) (ζ : ℂ) (b E : ℂ → ℂ) (δ : ℝ), Window h δ ζ b E →
        let g := forcing h τ b E j
        MemLp g 2 ∧ h * (∫ x : ℝ, ‖g x‖^2) ≤ (C*(1+‖ζ‖)^2)^2 := by
  refine ⟨16*forcingCost,mul_pos (by norm_num) forcingCost_pos,
    fun h hh hs τ ht j ζ b E δ w => ?_⟩
  obtain ⟨hm,hb⟩ := (w.bounds hh (ht.abs_eq hh).le).forcing_L2 hh hs ht j
  have hc := forcingCost_pos
  refine ⟨hm,hb.trans (pow_le_pow_left₀ (by positivity) ?_ 2)⟩
  have hn : 4 + ‖ζ‖ ≤ 4*(1+‖ζ‖) := by linarith [norm_nonneg ζ]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn 2) hc.le).trans_eq
    (by ring)

theorem Window.denom (w : Window h δ ζ (ratio A h 0) E) (hh : 0 < h)
    {y : ℂ} (hl : -h ≤ y.im) (hr : y.im ≤ h/2) : A.val h (y + pt 0 h) ≠ 0 := by
  let t := max (-(h/2)) y.im
  have ht : |t| ≤ h/2 := abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) hr⟩
  obtain ⟨ε,ha,hε⟩ := w.small hh ht
  have hz : (y - pt 0 t).im ∈ Set.uIcc 0 (-(h/2)) := by
    rw [Set.uIcc_of_ge (by linarith : -(h/2) ≤ 0),Set.mem_Icc,Complex.sub_im,pt_im]
    unfold t
    rcases le_total (-(h/2)) y.im with h₁|h₁
    · rw [max_eq_right h₁]; constructor <;> linarith
    rw [max_eq_left h₁]; constructor <;> linarith
  intro hx
  have h₁ := ha.near_one _ hz
  simp [shift,ratio,prev,hx] at h₁
  exact (not_lt_of_ge h₁) hε

theorem Window.valid (w : Window h δ ζ (ratio A h 0) E) (hh : 0 < h) :
    Valid A h := by
  intro τ ht x
  rw [abs_le] at ht
  exact w.denom hh (by simp; linarith) (by simpa using ht.2)

theorem window_neighborhood {v : Params} (hw : -4 < v.1.re)
    (ha : (upper l v).a ≠ 0) (hb : (upper l v).b ≠ 0)
    (hu : ∀ x : ℝ, (upper l v).val 0 x ≠ 0) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 < H ∧ ∀ᶠ w in 𝓝 v,
      ∀ h : ℝ, h ≤ H → Window h δ w.1 (ratio (upper l w) h 0)
        (companion (upper l w) (lower l w) h 0 w.1) := by
  obtain ⟨δ,H,hδ,hδ',hH,hnb⟩ := local_window hw ha hb hu
  refine ⟨δ,H,hδ,hH,?_⟩
  filter_upwards [hnb] with w hw'
  intro h hh
  refine ⟨hδ,hδ',hw'.1,fun τ ht => ?_⟩
  rw [shift_ratio,shift_companion]
  exact hw'.2 h hh τ ht

theorem chart_rows (p : Construction h e s k) (hh : 0 < h) (hsmall : h < 1/8)
    (hs : Surface e s k)
    (w : Window h δ e (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e)) :
    ∃ W, Ordinary p W ∧ ∀ τ, Side h τ → ∀ j,
      ∃ u, Regularized h τ (ratio (U e s k l) h 0) (companion (U e s k l) (V s k l) h 0 e)
        (scalarRow p W l j) u j := by
  obtain ⟨ε,ha,hε⟩ := w.2.2.2 0 (by rw [abs_zero]; positivity)
  rw [shift_ratio,shift_companion] at ha
  have hf := chart_framed p hh hsmall hs w.1 w.2.1 (by simpa using w.2.2.1)
    (l := l) ha hε
  obtain ⟨W,hw⟩ := SmoothCylinder.Frame.ordinary_exists hf
  exact ⟨W,hw,fun _ ht j => row_regularized p hh hsmall hs hw (w.valid hh) ht j⟩

end CriticalAMO.AntiDecay
