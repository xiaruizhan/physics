module

public import AA_WindowWeak

/-! # Parameter derivatives in the actual scalar companion chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin.Companion
open HalfShift HalfShift.Chart AntiDecay Set

variable {h τ δ : ℝ} {l : ℂ} {w : Params}

def b (h : ℝ) (l : ℂ) (w : Params) := ratio (upper l w) h 0

def E (h : ℝ) (l : ℂ) (w : Params) :=
  companion (upper l w) (lower l w) h 0 w.1

def good (h δ : ℝ) (l : ℂ) (w : Params) :=
  Window h δ w.1 (b h l w) (E h l w)

def L (h τ : ℝ) (l : ℂ) (w : Params) :=
  op h (AntiDecay.shift τ (b h l w)) (AntiDecay.shift τ (E h l w))

def g (h τ : ℝ) (l : ℂ) (j : Fin 2) (w : Params) :=
  forcing h τ (b h l w) (E h l w) j

theorem upper_diff (h : ℝ) (l z : ℂ) :
    Differentiable ℂ (fun w => (upper l w).val h z) := by
  simp only [upper,B,Laurent.val]
  fun_prop

theorem lower_diff (h : ℝ) (l z : ℂ) :
    Differentiable ℂ (fun w => (lower l w).val h z) := by
  simp only [lower,D,Laurent.val]
  fun_prop

theorem good.diff (hw : good h δ l w) (hh : 0 < h)
    (z : ℂ) (hl : -h ≤ z.im) (hu : z.im ≤ h/2) :
    DifferentiableAt ℂ (fun v => b h l v z) w ∧
    DifferentiableAt ℂ (fun v => E h l v z) w := by
  have hn : (fun v => (upper l v).val h (prev 0 h z)) w ≠ 0 := by
    simpa [prev] using Window.denom (A := upper l w) hw hh hl hu
  have hb : DifferentiableAt ℂ (fun v => b h l v z) w :=
    by
      simp only [b,ratio,div_eq_mul_inv]
      exact (upper_diff h l (z+pt 0 0) w).mul
        ((upper_diff h l (prev 0 h z) w).inv hn)
  refine ⟨hb,(DifferentiableAt.sub ?_ (lower_diff h l (z+pt 0 0) w)).add
    (hb.mul (lower_diff h l (prev 0 h z) w))⟩
  unfold HalfShift.Harper.coeff HalfShift.Harper.diagonal
  fun_prop

theorem good.polar_diff (hw : good h δ l w) (hh : 0 < h) (τ : ℝ) (j : Fin 2) (z : ℂ) :
    DifferentiableAt ℂ (fun v => polarPart h τ (b h l v) (E h l v) j z) w := by
  obtain ⟨hb,he⟩ := hw.diff hh 0 (by simp; linarith) (by simp; positivity)
  by_cases ht : τ < 0 <;> fin_cases j <;>
    simp [polarPart,residue,ht] <;> fun_prop

theorem good.line_diff (hw : good h δ l w) (hh : 0 < h) (ht : Side h τ)
    (u : Trial) (j : Fin 2) (x : ℝ) :
    DifferentiableAt ℂ (fun v => L h τ l v u x) w ∧
    DifferentiableAt ℂ (fun v => g h τ l j v x) w := by
  have ha := abs_le.mp (ht.abs_eq hh).le
  obtain ⟨hb,he⟩ := hw.diff hh (x + pt 0 τ) (by simp; linarith) (by simpa using ha.2)
  have hp := hw.polar_diff hh τ j
  simp only [L,g,op,LinearMap.coe_mk,AddHom.coe_mk,forcing,Chart.difference,AntiDecay.shift]
  constructor
  · exact ((differentiableAt_const _).add (hb.mul_const _)).sub (he.mul_const _)
  exact ((hp _ |>.add (hb.mul (hp _))).sub (he.mul (hp _))).neg

end CriticalAMO.Galerkin.Companion
