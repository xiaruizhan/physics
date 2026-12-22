module

public import AA_AntiDecayBounds
public import AA_HarperCoercive

/-! # Excluding a nontrivial ordinary bundle on the Harper ray

Lift a vanishing section directly. Its first scalar component would be
an exponentially decreasing solution, contradicting the R1 estimate.
Both signs s = ±1 of the Harper normalization are allowed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.AntiDecay
open Matrix Filter RealUpper Monodromy HalfShift FrameSection
open SmoothCylinder (analytic_mulVec)
open Tangent (Mat c0 p0 q0)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise Real

variable {h e k : ℝ} {s : ℂ} {u : ℂ → Vec} {L R : Mat}

theorem point_prev (h : ℝ) (y : ℂ) : point h (y + pt 0 (-h)) = point h y + h := by
  simp only [point,pt,Complex.ofReal_zero,Complex.ofReal_neg,zero_add]
  linear_combination -(h : ℂ) * Complex.I_sq

theorem phase_point (h : ℝ) (y : ℂ) : GaussianEnd.phase (point h y) = Harper.ray h y := by
  rw [GaussianEnd.phase,point,Harper.ray]
  congr 1
  ring

theorem raw_point (h e : ℝ) (s : ℂ) (k : ℝ) (y : ℂ) :
    raw e s k (point h y) =
      c0 e s (I*k) - Harper.ray h y • p0 (I*k) - (Harper.ray h y)⁻¹ • q0 (I*k) := by
  rw [raw,phase_point]
  rfl

theorem succ_prev (h : ℝ) (y : ℂ) : y + pt 0 h + pt 0 (-h) = y := by
  simp [pt]

theorem pt_add (x a : ℝ) : (x : ℂ) + pt 0 a = pt x a := by simp [pt]

theorem real_zero {f : ℂ → ℂ} (hf : Differentiable ℂ f) (he : ∀ x : ℝ, f x = 0) :
    ∀ z, f z = 0 := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr hx
  have hz : f = fun _ => 0 := by
    apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ))
      (fun z _ => hf.analyticAt z) (fun _ _ => analyticAt_const)
    intro hn
    obtain ⟨x,hx⟩ := (ht.eventually hn).exists
    exact hx (he x)
  exact fun z => congrFun hz z

def wave (p : Construction h e s k) (u : ℂ → Vec) (L : Mat) (y : ℂ) :=
  L *ᵥ (base k *ᵥ lift p u (point h y))

def first (p : Construction h e s k) (u : ℂ → Vec) (L : Mat) (y : ℂ) :=
  wave p u L y 0

variable (p : Construction h e s k)

theorem wave_shift (u : ℂ → Vec) (hr : R*L = 1) (y : ℂ) :
    wave p u L (y + pt 0 (-h)) =
      (L * (-raw e s k (point h y)) * R) *ᵥ wave p u L y := by
  simp only [wave,point_prev,lift_input,mulVec_mulVec,mul_neg,
    base_transfer,neg_mul,mul_assoc,← mul_assoc R L,hr,one_mul]

theorem wave_ne (hu : ∀ z, u z ≠ 0) (hL : L.det ≠ 0) (y : ℂ) :
    wave p u L y ≠ 0 := by
  intro he
  have hx := mulVec_injective_of_det_ne_zero hL (he.trans (mulVec_zero _).symm)
  exact lift_ne p hu _ (mulVec_injective_of_det_ne_zero (base_unit k).ne_zero
    (hx.trans (mulVec_zero _).symm))

theorem first_entire (hu : Regular p.D.atlas u) (L : Mat) :
    Differentiable ℂ (first p u L) := by
  intro y
  have hx : AnalyticAt ℂ (wave p u L) y :=
    analytic_mulVec analyticAt_const (analytic_mulVec analyticAt_const
      ((lift_analytic p hu _).fun_comp (f := point h) (by unfold point; fun_prop)))
  exact differentiableAt_pi.mp hx.differentiableAt 0

theorem first_strip (hh : 0 < h) (hs : h < 1/8) (hu : Regular p.D.atlas u)
    (hi : Vanishes u) (L : Mat) : ∃ c, OnStrip (first p u L) (-h) h c (5*π) := by
  obtain ⟨c,hc,he⟩ := strip_five p hh hs hu hi
  refine ⟨2 * ‖L‖ * (2 * ‖base k‖) * c,by positivity,fun z _ => first_entire p hu L z,?_⟩
  intro y hy
  rw [Set.uIcc_of_le (by linarith : -h ≤ h),Set.mem_Icc] at hy
  have hx := he y (abs_le.mpr hy)
  apply (norm_le_pi_norm (wave p u L y) 0).trans
  apply (norm_apply L _).trans
  apply (mul_le_mul_of_nonneg_left (norm_apply (base k) _) (by positivity)).trans
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
      (by norm_num)) (norm_nonneg _)) (by norm_num)

section Harper
variable (q : Construction h e s 0)

theorem harper_matrix (h e : ℝ) (s y : ℂ) :
    -raw e s 0 (point h y) = !![Harper.diagonal h e y,-s;s,0] := by
  rw [raw_point]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c0,p0,q0,Harper.diagonal]

theorem harper_system (u : ℂ → Vec) (y : ℂ) :
    first q u 1 (y + pt 0 (-h)) = Harper.diagonal h e y * first q u 1 y -
      s * wave q u 1 y 1 ∧ wave q u 1 (y + pt 0 (-h)) 1 = s * first q u 1 y := by
  have hw := wave_shift q u (show (1 : Mat) * 1 = 1 by simp) y
  rw [one_mul,mul_one,harper_matrix] at hw
  simp [first,hw,Matrix.mulVec,dotProduct,Fin.sum_univ_two,sub_eq_add_neg]

theorem harper_difference (hs : s^2 = 1) (u : ℂ → Vec) (x : ℝ) :
    Harper.difference h 0 e (first q u 1) x = 0 := by
  have hw := (harper_system q u (x + pt 0 h)).2
  rw [succ_prev] at hw
  have hx := (harper_system q u x).1
  rw [hw,← mul_assoc,← sq,hs,one_mul] at hx
  rw [pt_add,pt_add] at hx
  rw [Harper.difference,Harper.coeff,pt_zero,Complex.ofReal_zero,add_zero,hx,
    sub_add_cancel,sub_self]

theorem harper_no_vanishing (hh : 0 < h) (hsmall : h < 1/8)
    (he : -1 < e) (hs : s^2 = 1) :
    ¬ CriticalAMO.Frame.HasVanishingSection q.D.atlas := by
  rintro ⟨u,n,hu,hn,h₁,hi⟩
  obtain ⟨c,hc⟩ := first_strip q hh hsmall hu (hi.vanishes h₁) 1
  have hzero := Harper.kernel_eq_zero hc (by linarith [Real.pi_pos]) (by linarith)
    (τ := 0) (by rw [abs_zero]; positivity) (ζ := (e : ℂ)) (by simpa using he)
    (harper_difference q hs u)
  have hfirst := real_zero (first_entire q hu 1) hzero
  have hsecond := (harper_system q u (0 + pt 0 h)).2
  rw [succ_prev,hfirst,mul_zero] at hsecond
  apply wave_ne q hn (L := 1) (by simp) 0
  funext i
  fin_cases i
  · exact hfirst 0
  · exact hsecond

/-- On the real Harper half-line the ordinary bundle is forced to
be trivial, at a common small-frequency threshold for every e > -1. -/
theorem harper_framed (hh : 0 < h) (hsmall : h < 1/8) (he : -1 < e) (hs : s^2 = 1) :
    CriticalAMO.Frame.Framed q.D.atlas :=
  (q.D.dichotomy q.N.freq q.N.entire).resolve_left (harper_no_vanishing q hh hsmall he hs)

theorem harper_ordinary (hh : 0 < h) (hsmall : h < 1/8) (he : -1 < e) (hs : s^2 = 1) :
    ∃ W, q.D.F.Ordinary (q.D.δ/2) (2*q.D.δ⁻¹) W :=
  SmoothCylinder.Frame.ordinary_exists (harper_framed q hh hsmall he hs)

end Harper

theorem harper_solution (hh : 0 < h) (hsmall : h < 1/8) (he : -1 < e)
    (hd : Gauss.SmallDivisor h) (hs : s^2 = 1) :
    ∃ B A P Q, FirstSolution h (realTransfer e s 0) B A P Q := by
  have hu : ‖s‖ = 1 := by
    have h₁ : ‖s‖^2 = 1 := by rw [← norm_pow,hs,norm_one]
    nlinarith [norm_nonneg s]
  have hsurf : Surface e s 0 := by simp [Surface,hs]
  obtain ⟨q⟩ := construct hu hsurf hh hd
  have hf := harper_framed q hh hsmall he hs
  obtain ⟨W,p⟩ := SmoothCylinder.Frame.ordinary_exists hf
  exact ⟨_,_,_,_,first_solution hu hsurf hh q.N hf p⟩

end CriticalAMO.AntiDecay
