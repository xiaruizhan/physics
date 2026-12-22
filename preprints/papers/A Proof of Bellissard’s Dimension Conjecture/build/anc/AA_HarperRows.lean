module

public import AA_HarperFamily
public import AA_AntiDecayHarperRows
public import AA_HarperAnchors

/-! # Polynomially bounded holomorphic continuations of actual frame samples -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open HalfShift AntiDecay Monodromy
open Tangent (Mat)
open FrameSection (Vec)
open scoped Matrix.Norms.Elementwise

variable {h τ : ℝ} {j : Fin 2} {y : ℂ}

def polar (h τ : ℝ) (j : Fin 2) (y z : ℂ) :=
  polarPart h τ (fun _ => 1) (Harper.diagonal h z) j y

theorem polar_analytic (h τ : ℝ) (j : Fin 2) (y z : ℂ) :
    AnalyticAt ℂ (polar h τ j y) z := by
  apply Differentiable.analyticAt
  unfold polar polarPart residue
  by_cases ht : τ < 0 <;> fin_cases j <;> simp [ht,Harper.diagonal]

def polarCap (h τ : ℝ) (y : ℂ) := ‖pole h y‖ + 2 * ‖pole h (y-pt 0 (2*τ))‖

theorem polar_growth (h τ : ℝ) (j : Fin 2) (y z : ℂ) :
    ‖polar h τ j y z‖ ≤ polarCap h τ y * (1+‖z‖)^2 := by
  have ha : ‖(![1,0] : Vec) j‖ ≤ (1+‖z‖)^2 := by
    have h1 : ‖(![1,0] : Vec) j‖ ≤ 1 := by fin_cases j <;> simp
    nlinarith [norm_nonneg z]
  have hb : ‖residue τ (fun _ => 1) (Harper.diagonal h z) j‖ ≤ 2*(1+‖z‖)^2 :=
    ((harper_coeff_bound h τ z).residue_le j).trans (by nlinarith [norm_nonneg z])
  unfold polar polarPart polarCap
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,add_mul,mul_assoc,mul_left_comm (2:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem domain_open : IsOpen Barrier.domain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem regular_extension {J : Type*} {e : J → ℝ} {f : J → ℂ → ℂ}
    (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ) (he : ∀ i, -1 < e i)
    (hr : ∀ i, ∃ u, Regularized h τ (fun _ => 1) (Harper.diagonal h (e i)) (f i) u j)
    (hy : |y.im-τ| ≤ h/4) :
    ∃ (F : ℂ → ℂ) (B : ℝ), 0 ≤ B ∧ AnalyticOnNhd ℂ F Barrier.domain ∧
      (∀ z ∈ Barrier.domain, ‖F z‖ ≤ B * (1+‖z‖)^2) ∧ ∀ i, F (e i) = f i y := by
  obtain ⟨C,hC,hf⟩ := harper_family
  choose u hu using hr
  have hp (i) : (e i : ℂ) ∈ Barrier.domain := he i
  have hv (i) : u i ∈ space h := (hu i).strip
  have hL (i) : harperOp h τ (e i) (u i) = source h τ j (e i) :=
    funext (hu i).solve
  obtain ⟨g,hg,hb,heq⟩ := (hf h hh hs τ ht j).extend domain_open
    (by unfold bound; fun_prop) hp hv hL (w := y - pt 0 τ) (by simpa using hy)
  refine ⟨fun z => polar h τ j y z + g z,polarCap h τ y + 4*C/h,
    by unfold polarCap; positivity,fun z hz => (polar_analytic _ _ _ _ _).add (hg z hz),?_,?_⟩
  · intro z hz
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (polar_growth _ _ _ _ _) (hb z hz))
  intro i
  dsimp only
  rw [heq]
  exact (hu i).value y hy

variable {c : ∀ E : ℝ, -1 < E → Construction h E (-1) 0}
    {W : ∀ E : ℝ, -1 < E → ℂ → Mat}

theorem entry (hh : 0 < h) (hs : h < 1/8)
    (hw : ∀ E he, Ordinary (c E he) (W E he)) (hy : |y.im - -(h/2)| ≤ h/4)
    (i j : Fin 2) :
    ∃ (F : ℂ → ℂ) (B : ℝ), 0 ≤ B ∧ AnalyticOnNhd ℂ F Barrier.domain ∧
      (∀ z ∈ Barrier.domain, ‖F z‖ ≤ B * (1+‖z‖)^2) ∧
      ∀ (E : ℝ) he, F E = ((c E he).D.F.lift (W E he) (point h y) *
        ((c E he).D.F.lift (W E he) (point h 0))⁻¹) i j := by
  let t : ℝ := if i = 0 then -(h/2) else h/2
  let r := if i = 0 then y else y + pt 0 h
  let e : Set.Ioi (-1 : ℝ) → ℝ := Subtype.val
  let f := fun E : Set.Ioi (-1 : ℝ) => scalarRow (c E E.property) (W E E.property) 0 j
  have ht : Side h t := by unfold Side t; split <;> simp
  have hr : |r.im-t| ≤ h/4 := by
    dsimp [r,t]
    split
    · exact hy
    rw [Complex.add_im,pt_im,show y.im + h - h/2 = y.im - -(h/2) by ring]
    exact hy
  have hu (E : Set.Ioi (-1 : ℝ)) :
      ∃ u, Regularized h t (fun _ => 1) (Harper.diagonal h (e E)) (f E) u j :=
    harper_row_regularized _ (hw E E.property) hh hs ht j
  obtain ⟨F,B,hB,ha,hb,heq⟩ := regular_extension hh hs ht (fun E => E.property) hu hr
  let d := if i = j then divisor h y else -divisor h y
  refine ⟨fun z => d * F z, ‖d‖ * B,by positivity,fun z hz =>
    analyticAt_const.mul (ha z hz),?_,?_⟩
  · intro z hz
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)
  intro E he
  rw [harper_recover (c E he) (hw E he) hh (Side.center_ne (.inl rfl) hh hy)]
  exact congrArg (d * ·) (heq ⟨E,he⟩)

theorem harper_anchors (hh : 0 < h) (hs : h < 1/8)
    (hw : ∀ E he, Ordinary (c E he) (W E he)) : HarperAnchors h c W := by
  intro y _ hlo hhi
  have hy : |y.im - -(h/2)| ≤ h/4 := abs_le.mpr ⟨by linarith, by linarith⟩
  choose F B hB ha hb heq using entry hh hs hw hy
  let K := ∑ i, ∑ j, B i j
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB _ _
  refine ⟨fun z => Matrix.of fun i j => F i j z,?_,⟨K,2,hK,?_⟩,?_⟩
  · intro z hz
    exact (analyticAt_pi_iff (f := fun i z => fun j => F i j z)).mpr fun i =>
      (analyticAt_pi_iff (f := fun j z => F i j z)).mpr fun j => ha i j z hz
  · intro z hz
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    have hik : B i j ≤ K := by
      unfold K
      simp only [Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp <;>
        linarith [hB 0 0,hB 0 1,hB 1 0,hB 1 1]
    exact (hb i j z (show -1 < z.re by linarith)).trans
      (mul_le_mul_of_nonneg_right hik (sq_nonneg _))
  intro E he
  exact Matrix.ext fun i j => heq i j E he

/-- R7 with no prior hypotheses on the parameter dependence, and
no input frames postulated. -/
theorem actual_anchors (hh : 0 < h) (hs : h < 1/8) (hd : Gauss.SmallDivisor h) :
    ∃ (c : ∀ E : ℝ, -1 < E → Construction h E (-1) 0)
      (W : ∀ E : ℝ, -1 < E → ℂ → Mat),
      (∀ E he, Ordinary (c E he) (W E he)) ∧ HarperAnchors h c W := by
  have hx (E : ℝ) : Nonempty (Construction h E (-1) 0) :=
    construct (by simp) (by simp [RealUpper.Surface]) hh hd
  let c := fun (E : ℝ) (_ : -1 < E) => Classical.choice (hx E)
  choose W hw using (fun (E : ℝ) (he : -1 < E) =>
    harper_ordinary (c E he) hh hs he (by simp))
  exact ⟨c,W,hw,harper_anchors hh hs hw⟩

end CriticalAMO.Galerkin
