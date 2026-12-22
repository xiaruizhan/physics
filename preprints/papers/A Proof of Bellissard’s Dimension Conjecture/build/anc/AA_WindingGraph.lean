module

public import AA_WindingGauge
public import AA_WindingEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The spectral equivalence is intrinsic to each point of the graph -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set RealWinding Monodromy RealUpper ChartTransition Matrix
open Monodromy.Exterior (coord)
open Complex (I)
open scoped Matrix.Norms.Elementwise

variable {h : ℝ} {p q : Point}

def outputPoint : ChartPoint → Point → Prop
  | .inl z, v => coord v = z
  | .inr E, v => coord v = (0,E)

theorem spectrum_coord (h : ℝ) (he : coord p = coord q) :
    Point.spectral h p ↔ Point.spectral h q := by
  have he' : p.e = q.e := congrArg Prod.snd he
  have hb : p.s*(I*p.k) = q.s*(I*q.k) := congrArg Prod.fst he
  have hk : |p.k| = |q.k| := by
    simpa [norm_mul,p.phase_unit,q.phase_unit] using congrArg norm hb
  change Spectrum h (raw p.e p.s p.k) ↔ Spectrum h (raw q.e q.s q.k)
  rw [he']
  by_cases h₀ : p.k = 0
  · have h₁ : q.k = 0 := abs_eq_zero.mp (hk.symm.trans (by simp [h₀]))
    have a := p.surface
    have b := q.surface
    simp [Surface,h₀,h₁] at a b
    rw [h₀,h₁]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_left_inj.mp (a.trans b.symm)) with hs|hs
    · rw [hs]
    · rw [hs]
      simpa using (spectrum_flip (h := h) q.e 0 q.s).symm
  have hn : I*p.k ≠ 0 := by simp [h₀]
  rcases abs_eq_abs.mp hk with h₁|h₁
  · have hs : p.s = q.s := mul_right_cancel₀ hn (by rwa [← h₁] at hb)
    rw [hs,h₁]
  · have hk' : q.k = -p.k := by rw [h₁,neg_neg]
    have hs : p.s = -q.s := by
      rw [hk',Complex.ofReal_neg,mul_neg,mul_neg,← neg_mul] at hb
      exact mul_right_cancel₀ hn hb
    rw [show q.s = -p.s by rw [hs,neg_neg],hk']
    exact spectrum_flip _ _ _

theorem graph_step {z : ChartPoint} (hg : ChartGraph h (coord p) z) :
    ∃ a b : Point, coord a = coord p ∧ outputPoint z b ∧
      Monodromy.Step h a.matrix b.matrix := by
  obtain ⟨e,s,k,c,hu,hs,-,he,hc⟩ := hg
  refine ⟨⟨e,s,k,hu,hs⟩,?_⟩
  cases z with
  | inl z =>
    obtain ⟨W,E,u,t,X,-,w,hw⟩ := hc
    have ht : t = I*t.im := by apply Complex.ext <;> simp [w.imaginary]
    have hm : Surface E u t.im := by rw [Surface,← ht]; exact w.relation
    refine ⟨⟨E,u,t.im,w.unit,hm⟩,he,?_,?_⟩
    · change (u*(I*t.im),E) = z
      rwa [← ht]
    apply Monodromy.Step.input_basis
    refine ⟨inBasis c.D.F W X,1,0,X.det,.inl rfl,w.inv,w.entire,w.det,fun z => ?_,fun z => ?_⟩
    · rw [one_smul,w.input]
    · rw [w.output,Complex.ofReal_zero,add_zero]
      change _ = _ * (raw E u t.im (z/h))ᵀ
      rw [raw,← ht]
      rfl
  | inr E =>
    obtain ⟨-,B,D,-,w⟩ := hc
    refine ⟨harper E,he,by simp [outputPoint,coord,harper],?_⟩
    apply Monodromy.Step.input_basis
    refine ⟨B,-1,-1/(2*h),D,.inr rfl,w.det_ne,fun z => (w.entire z).differentiableAt,
      w.det,fun z => ?_,fun z => ?_⟩
    · rw [w.input,neg_mul,neg_one_smul]
    · rw [w.output,anti_output]
      rfl

theorem graph_spectrum (hh : 0 < h) {z : ChartPoint} (hg : ChartGraph h (coord p) z)
    (hq : outputPoint z q) :
    Point.spectral h p ↔ Point.spectral (Gauss.step h) q := by
  obtain ⟨a,b,ha,hb,hw⟩ := graph_step hg
  have hq' : coord b = coord q := by
    cases z <;> exact hb.trans hq.symm
  exact (spectrum_coord h ha).symm.trans
    ((Point.step_spectral (p := a) (q := b) hw hh).trans (spectrum_coord _ hq'))

/-- The orbit of a signed point under change of sign, reversal of
both signed coordinates, and change of chart. -/
inductive ChartOrbit (h : ℝ) : Point → Point → Prop
  | same {u v} : coord u = coord v → ChartOrbit h u v
  | horizontal {u v} : v.e = -u.e → v.s = -u.s → v.k = u.k → ChartOrbit h u v
  | vertical {u v} : u.k ≠ 0 → v.s = Recip.turn h / u.s → v.k = -u.k⁻¹ → ChartOrbit h u v
  | symm {u v} : ChartOrbit h u v → ChartOrbit h v u
  | trans {u v w} : ChartOrbit h u v → ChartOrbit h v w → ChartOrbit h u w

theorem ChartOrbit.refl (h : ℝ) (p : Point) : ChartOrbit h p p := .same rfl

theorem ChartOrbit.spectral (hc : ChartOrbit h p q) :
    Point.spectral h p ↔ Point.spectral h q := by
  induction hc with
  | same he => exact spectrum_coord _ he
  | @horizontal u v he hs hk =>
    change Spectrum h (raw u.e u.s u.k) ↔ Spectrum h (raw v.e v.s v.k)
    rw [he,hs,hk]
    exact spectrum_J _ _ _
  | vertical hk hs ht => exact Inversion.spectrum hk hs ht
  | symm _ ih => exact ih.symm
  | trans _ _ ha hb => exact ha.trans hb

open LabelLattice

/-- It is enough for the graph to lift in *some* ordinary chart:
both input and output representatives may have changed charts. -/
def GraphLift (h h' : ℝ) (F : P → P) : Prop :=
  ∀ p (hp : p ∈ cell) q (hq : q ∈ cell) j, F p = q + embed j →
    ∃ v w : Point, ChartOrbit h (point h p hp) v ∧
      ChartGraph h (coord v) (.inl (coord w)) ∧ ChartOrbit h' w (point h' q hq)

theorem GraphLift.spectral {F : P → P} (hg : GraphLift h (Gauss.step h) F)
    (hh : 0 < h) {p q : P} (hp : p ∈ cell) (hq : q ∈ cell) {j : LabelLattice.Z}
    (he : F p = q + embed j) :
    Point.spectral h (point h p hp) ↔
      Point.spectral (Gauss.step h) (point (Gauss.step h) q hq) := by
  obtain ⟨v,w,hv,ha,hw⟩ := hg p hp q hq j he
  exact hv.spectral.trans ((graph_spectrum hh ha (q := w) rfl).trans hw.spectral)

end CriticalAMO.Winding
