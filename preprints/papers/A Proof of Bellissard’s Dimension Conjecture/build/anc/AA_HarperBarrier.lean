module

public import AA_HarperRows
public import AA_HarperR8
public import AA_TransferSpectrum

/-! # Exponential flattening on the actual Harper line

Here the input consists only of the arithmetic and size assumptions on h.
The witnesses are common to the analytic, dynamical and spectral assertions.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Filter Barrier Complex
open scoped Topology

variable {h : ℝ}

theorem harper_barrier (hh : 0 < h) (hs : h < 1/8) (hd : Gauss.SmallDivisor h) :
    ∃ (g : ℂ → ℂ) (K : ℝ) (m : ℕ), AnalyticOnNhd ℂ g domain ∧ 0 ≤ K ∧
      (∀ z : ℂ, 0 ≤ z.re → ‖g z‖ ≤ K*(1+‖z‖)^m) ∧
      (∀ᶠ x : ℝ in 𝓝 0, g x * g (-x) = 1) ∧
      (∀ E : ℝ, -1 < E → ∃ q : Point, Step h (harper E).matrix q.matrix ∧
        ChartGraph h (0,E) (.inl (q.s*(I*q.k),q.e)) ∧ g E = ((q.k^2 : ℝ) : ℂ)) ∧
      ∀ x : ℝ, 0 ≤ x → ‖g x‖ ≤ Real.exp (-(Real.log 2 * rate * min x 1 / h)) := by
  obtain ⟨c,W,hw,a⟩ := Galerkin.actual_anchors hh hs hd
  obtain ⟨g,K,m,hg,hK,hb,hm,hr⟩ := a.r8 hw hh hd
  refine ⟨g,K,m,hg,hK,hb,hr,hm,Barrier.r9 hh hs.le hg hK hb ?_ hr⟩
  intro E he
  obtain ⟨q,hq,_,heq⟩ := hm E he
  exact ⟨q,hq,heq⟩

theorem ae_harper_flattening : ∀ᵐ h ∂frequencies, h < 1/8 →
    ∀ E : ℝ, 0 ≤ E → ∃ q : Point, Step h (harper E).matrix q.matrix ∧
      ChartGraph h (0,E) (.inl (q.s*(I*q.k),q.e)) ∧
      (E ∈ energies h ↔ Point.spectral (Gauss.step h) q) ∧
      q.k^2 ≤ Real.exp (-(Real.log 2 * rate * min E 1 / h)) := by
  filter_upwards [ae_good_tails,ae_irrational_frequency] with h ht hi hs E hE
  have hh : 0 < h := (ht 0).1
  obtain ⟨g,_,_,_,_,_,_,hm,hb⟩ := harper_barrier hh hs (ht 0).2
  obtain ⟨q,ha,hc,he⟩ := hm E (by linarith)
  have hu := hb E hE
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hu
  exact ⟨q,ha,hc,(harper_spectrum hi E).trans
    (Point.step_spectral (p := harper E) (q := q) ha hh),hu⟩

end CriticalAMO.Monodromy
