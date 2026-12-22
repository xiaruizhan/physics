module

public import AA_StabilityClose
public import AA_StabilityActual

/-! # Estimates valid before making any choice of a neighboring ordinary frame -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

def Test (h Y : ℝ) (F : Germ) (A : Family) (K : ℝ) (q r : Point) : Prop :=
  ∀ {V U : Family} {σ : ℂ} {b : ℝ},
    Solution h (system q) (ends h F q) σ V →
    Solution h (system r) (ends h F r) σ U →
    ‖σ‖ = 1 → (σ = -1 ∨ V 0 = U 0) →
    (∀ z ∈ box h Y, ‖change A U z‖ ≤ b) →
    ∀ z ∈ box h Y, ‖change A V z - change A U z‖ ≤ K*dist q r*b

variable {h Y K : ℝ} {p q r : Point} {F : Germ} {A W : Family}

theorem Reference.test (a : Reference h Y (system p) (ends h F p) A)
    (hh : 0 < h) (hy : 0 < Y) (hv : ∀ᶠ q in 𝓝 p, Valid h Y F q)
    (he : ∀ z : ℂ, Y ≤ |z.im| → Local p z (ends h F)) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : Point × Point in 𝓝 (p,p), Test h Y F A K x.1 x.2 := by
  obtain ⟨δ,B,hδ,hB,ht⟩ := relative_bound hh hy
  obtain ⟨L,hL⟩ := a.close hδ he
  refine ⟨B*L+1,by positivity,?_⟩
  filter_upwards [hL,continuousAt_fst.eventually hv,continuousAt_snd.eventually hv] with x hc hx hy'
  intro V U σ b v u hs hn hb z hz
  have h₁ := a.relative (hx.collar hy) v
  have h₂ := a.relative (hy'.collar hy) u
  have h₃ : σ = -1 ∨ change A V 0 = change A U 0 :=
    hn.imp_right (fun e => by rw [change,change,e])
  apply (ht h₁ h₂ hs h₃ hc hb z hz).trans
  have hb' := (norm_nonneg _).trans (hb z hz)
  rw [← mul_assoc B]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) dist_nonneg) hb'

theorem zero_solution (h : ℝ) (M H : Family) (σ : ℂ) : Solution h M H σ 0 := by
  refine ⟨differentiable_const _,fun z => by simp,0,0,fun z _ => by simp [change]⟩

theorem Test.framed (t : Test h Y F A K q q) (hh : 0 < h) (hy : 0 < Y)
    (hd : Gauss.SmallDivisor h) (ha : ∀ z, (A z).det = 1)
    (hq : Valid h Y F q) (c : Build h q) : CriticalAMO.Frame.Framed c.D.atlas := by
  apply (c.D.dichotomy c.N.freq c.N.entire).resolve_left
  rintro ⟨u,n,hu,hn,h₁,hi⟩
  have hs := hq.anti hh hd hu (hi.vanishes h₁)
  have he := t hs (zero_solution h _ _ _) (by simp) (.inl rfl) (b := 0)
    (fun _ _ => by simp [change]) 0 (inside_box _ _ (core_inside hh _ (zero_core hh hy)))
  simp only [change,Pi.zero_apply,mul_zero,sub_zero] at he
  have h₀ := congrArg (fun X => A 0 * X) (norm_eq_zero.mp (he.antisymm (norm_nonneg _)))
  simp only [← Matrix.mul_assoc,adj_right (ha _),one_mul,mul_zero] at h₀
  exact anti_ne hn _ h₀

end CriticalAMO.Stability
