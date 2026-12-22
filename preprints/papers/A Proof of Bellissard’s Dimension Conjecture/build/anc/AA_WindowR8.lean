module

public import AA_WindowInterpolation

/-! # R8 on a fixed parameter window

All constants depend only on the size of the parameter window and
the common sample bound. They do not depend on the test curve, the
frequency, the point, the construction or the output basis.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.WindowAnchors
open Matrix HalfShift.Chart RealUpper SmoothCylinder
open Tangent (Mat c0 p0 q0)
open ChartTransition (Standard inBasis)
open AntiDecay (point)
open Complex (I)
open scoped Matrix.Norms.Elementwise Real

variable {h K M : ℝ} {S : Set Params} {J : Type*} {p : J → Point}
  {c : ∀ j, Construction h (p j).e (p j).s (p j).k} {W : J → ℂ → Mat}
  {A P Q : Params → Mat}

def inputCost (M : ℝ) : ℝ := Classical.choose (kernel_bound M)

theorem inputCost_spec (M : ℝ) : 0 ≤ inputCost M ∧
    ∀ x : Params, ‖x‖ ≤ M → ∀ z : ℂ, |z.im| ≤ 1 → ‖stepAt z x‖ ≤ inputCost M :=
  Classical.choose_spec (kernel_bound M)

def coeff (K M : ℝ) := coefficientCost (sampleCost K (inputCost M))

def budget (K M : ℝ) := 4*coeff K M+9

def height (P Q : Params → Mat) (x : Params) := (P x * Q x).trace - 1

theorem height_bound (a : Bound h (coeff K M) S P) (b : Bound h (coeff K M) S Q) :
    Bound h (budget K M) S (height P Q) := by
  have hu : Bound h 1 S (fun _ => (1 : ℂ)) := by
    simpa using Bound.of_uniform (C := 1) (F := fun _ => (1 : ℂ)) (S := S)
      a.pos a.small (fun _ _ _ _ => analyticAt_const) (by simp)
  exact ((a.mul b).trace.sub hu).mono (by unfold budget; linarith)

def Calibrated (p : Point) (c : Construction h p.e p.s p.k) (W : ℂ → Mat)
    (A P Q : Params → Mat) : Prop :=
  ∀ (E : ℝ) (s t : ℂ) (X : Mat), Standard c.D.F W E s t X →
    let B := (based p c W X (point h 0))ᵀ
    A p.params = Normal.change B (c0 E s t) ∧
    P p.params = Normal.change B (p0 t) ∧
    Q p.params = Normal.change B (q0 t)

theorem coefficients (a : WindowAnchors h S K p c W) (hw : ∀ j, (c j).IsOrdinary (W j))
    (hh : 0 < h) (hu : h ≤ 1) (hm : ∀ x ∈ S, ‖x‖ ≤ M) :
    ∃ A P Q : Params → Mat,
      Bound h (coeff K M) S A ∧ Bound h (coeff K M) S P ∧ Bound h (coeff K M) S Q ∧
      ∀ j, Calibrated (p j) (c j) (W j) A P Q := by
  have hs {x : ℝ} := a.sample (x := x) hw hh hu (inputCost_spec M).1
    (fun x hx => (inputCost_spec M).2 x (hm x hx))
  obtain ⟨T,R₀,ht,h₀,s₀⟩ := hs (x := 0) (by simpa using hh.le)
  obtain ⟨U,R₁,hU,h₁,s₁⟩ := hs (x := h/2) (by rw [abs_of_pos (by positivity)]; linarith)
  obtain ⟨V,R₂,hV,h₂,s₂⟩ := hs (x := h) (abs_of_pos hh).le
  have n : Nodes T U V := by
    refine ⟨by simpa using ht,?_,by simpa [hh.ne'] using hV⟩
    rw [hU,show 2*π*(h/2/h) = π by field_simp]
  obtain ⟨hA,hP,hQ⟩ := n.coefficients h₀ h₁ h₂
  refine ⟨_,_,_,hA,hP,hQ,fun j E s t X u => ?_⟩
  exact n.real_coefficients (based_det u _) (s₀ j E s t X u) (s₁ j E s t X u)
    (s₂ j E s t X u)

variable {v : Point} {d : Construction h v.e v.s v.k} {V : ℂ → Mat}

def Output (h : ℝ) (v : Point) (A P Q : Params → Mat) (q : Point) : Prop :=
  Step h v.matrix q.matrix ∧ (q.k = 0 → q.s = -1) ∧
    ((v.k = 0 → v.s = -1) →
      ChartGraph h (v.s*(I*v.k),v.e) (.inl (q.s*(I*q.k),q.e))) ∧
    height P Q v.params = ((q.k^2 : ℝ) : ℂ) ∧
    (A v.params).trace = q.e ∧
    ∃ B : Mat, B.det ≠ 0 ∧
      A v.params = Normal.change B (c0 q.e q.s (I*q.k)) ∧
      P v.params = Normal.change B (p0 (I*q.k)) ∧
      Q v.params = Normal.change B (q0 (I*q.k))

theorem Calibrated.output (a : Calibrated v d V A P Q) (hw : d.IsOrdinary V) (hh : 0 < h) :
    ∃ q : Point, Output h v A P Q q := by
  obtain ⟨E,s,t,X,u⟩ := ChartTransition.ordinary_standard v.phase_unit v.surface hh d.N
    (OrdinaryRigidity.framed hw) hw
  have ht : t = I*t.im := by apply Complex.ext <;> simp [u.imaginary]
  have hs : Surface E s t.im := by rw [Surface,← ht]; exact u.relation
  let B := (based v d V X (point h 0))ᵀ
  have hb : B.det ≠ 0 := by simp only [B,det_transpose]; exact based_det u _
  obtain ⟨hA,hP,hQ⟩ := a E s t X u
  refine ⟨⟨E,s,t.im,u.unit,hs⟩,?_,?_,?_,?_,?_,B,hb,?_,?_,?_⟩
  · apply Step.input_basis
    refine ⟨inBasis d.D.F V X,1,0,X.det,.inl rfl,u.inv,u.entire,u.det,fun z => ?_,
      fun z => ?_⟩
    · rw [one_smul,u.input]
    rw [u.output,Complex.ofReal_zero,add_zero]
    change _ = _ * (raw E s t.im (z/h))ᵀ
    rw [raw,← ht]
    rfl
  · intro hz
    apply u.sign
    rw [ht,show t.im = 0 from hz]
    simp
  · intro hv
    exact ⟨v.e,v.s,v.k,d,v.phase_unit,v.surface,hv,rfl,V,E,s,t,X,hw,u,by simp [← ht]⟩
  · change height P Q v.params = ((t.im^2 : ℝ) : ℂ)
    rw [height,hP,hQ,← Normal.change_mul hb,Normal.change_trace hb,
      (CriticalAMO.Frame.readout 0 0 t).2.1]
    nth_rw 1 [ht]
    simp [mul_pow]
  · rw [hA,Normal.change_trace hb,(CriticalAMO.Frame.readout E s t).1]
  · simpa only [← ht] using hA
  · simpa only [← ht] using hP
  · simpa only [← ht] using hQ

theorem r8 (a : WindowAnchors h S K p c W) (hw : ∀ j, (c j).IsOrdinary (W j))
    (hh : 0 < h) (hu : h ≤ 1) (hm : ∀ x ∈ S, ‖x‖ ≤ M) :
    ∃ A P Q : Params → Mat,
      Bound h (budget K M) S A ∧ Bound h (budget K M) S P ∧ Bound h (budget K M) S Q ∧
      Bound h (budget K M) S (height P Q) ∧ ∀ j, ∃ q, Output h (p j) A P Q q := by
  obtain ⟨A,P,Q,hA,hP,hQ,hc⟩ := a.coefficients hw hh hu hm
  have hb : coeff K M ≤ budget K M := by unfold budget; linarith [hA.nonneg]
  exact ⟨A,P,Q,hA.mono hb,hP.mono hb,hQ.mono hb,height_bound hP hQ,
    fun j => (hc j).output (hw j) hh⟩

end CriticalAMO.Monodromy.WindowAnchors
