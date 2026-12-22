module

public import AA_StabilityEnds
public import AA_RelativeBound

/-! # Uniform control of the two relative coefficients in the basic rectangle -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {h Y r : ℝ} {p : Point} {M H A : Family} {F : Germ} {S : Set ℂ}
  {f : Point → Family}

theorem Uniform.close (a : Uniform p S f) (hr : 0 < r) (he : ∀ z ∈ S, f p z = 1) :
    ∃ L : ℝ≥0, ∀ᶠ q : Point × Point in 𝓝 (p,p), ∀ z ∈ S, ‖f q.1 z - 1‖ ≤ r ∧
      ‖f q.1 z - f q.2 z‖ ≤ (L:ℝ)*dist q.1 q.2 := by
  obtain ⟨L,hL⟩ := a
  have hc : ContinuousAt (fun q : Point × Point => (q.1,p)) (p,p) := by fun_prop
  have hd : ContinuousAt (fun q : Point × Point => (L:ℝ)*dist q.1 p) (p,p) := by fun_prop
  refine ⟨L,?_⟩
  filter_upwards [hL,hc.eventually hL,hd.eventually_lt continuousAt_const
    (show (L:ℝ)*dist p p < r by simpa)] with q hq hp ht z hz
  rw [← he z hz,← dist_eq_norm,← dist_eq_norm]
  exact ⟨(hp z hz).trans ht.le,hq z hz⟩

theorem Reference.horizontal_local (a : Reference h Y M H A) (q : Point) (z : ℂ) :
    Local q z (fun x => horizontal h A (system x)) := by
  have hc : ContinuousAt (fun w : ℂ => A (w+h)) z :=
    a.sol.entire.continuous.continuousAt.comp (f := fun w : ℂ => w+h) (by fun_prop)
  exact ((independent q hc).rev.mul (local_system q z)).mul
    (independent q a.sol.entire.continuous.continuousAt)

theorem Reference.vertical_local (a : Reference h Y M H A)
    (he : ∀ z : ℂ, Y ≤ |z.im| → Local p z (ends h F)) (z : ℂ) (hz : Y ≤ |z.im|) :
    Local p z (fun q => vertical A H (ends h F q)) := by
  have hc := change_hol (a.sol.entire.analyticAt z) (a.collar.hol _ hz)
  exact ((independent p hc.continuousAt).mul (he z hz).rev).mul
    (independent p a.sol.entire.continuous.continuousAt)

theorem Reference.close (a : Reference h Y (system p) (ends h F p) A)
    (hr : 0 < r) (he : ∀ z : ℂ, Y ≤ |z.im| → Local p z (ends h F)) :
    ∃ L : ℝ≥0, ∀ᶠ q : Point × Point in 𝓝 (p,p),
      Close h Y r (L*dist q.1 q.2)
        (horizontal h A (system q.1)) (vertical A (ends h F p) (ends h F q.1))
        (horizontal h A (system q.2)) (vertical A (ends h F p) (ends h F q.2)) := by
  obtain ⟨K,hK⟩ := (uniform (compact_box h Y) fun z _ => a.horizontal_local p z).close
    hr (fun z _ => a.horiz z)
  have hs : IsCompact (box h Y ∩ {z : ℂ | Y ≤ |z.im|}) :=
    (compact_box h Y).inter_right (isClosed_le continuous_const Complex.continuous_im.abs)
  obtain ⟨L,hL⟩ := (uniform hs fun z hz => a.vertical_local he z hz.2).close
    hr (fun z hz => a.vert z hz.2)
  refine ⟨max K L,?_⟩
  filter_upwards [hK,hL] with q ha hb
  rw [NNReal.coe_max,max_mul_of_nonneg _ _ dist_nonneg]
  exact ⟨fun z hz => ⟨(ha z hz).1,(ha z hz).2.trans (le_max_left _ _)⟩,
    fun z hz ht => ⟨(hb z ⟨hz,ht⟩).1,(hb z ⟨hz,ht⟩).2.trans (le_max_right _ _)⟩⟩

end CriticalAMO.Stability
