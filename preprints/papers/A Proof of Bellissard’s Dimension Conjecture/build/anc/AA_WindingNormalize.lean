module

public import AA_WindingLocal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! # Returning a local representative to small coupling -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Decode CriticalAMO.Orientation PlaneWind
open Monodromy (Point)
open scoped NNReal Topology Stability

variable {h E₀ : ℝ} {p q : Point} {v : ℝ → P}

private def dualParams (h : ℝ) (z : Params) : Params :=
  let k := -z.2.2⁻¹
  let s := RotationJet.Angle.phase (Real.pi*h) / z.2.1
  (-(2*(1+k^2)*s.im)/k,s,k)

private theorem dual_smooth (h : ℝ) (hk : p.k ≠ 0) :
    ContDiffAt ℝ 1 (dualParams h) (params p) := by
  have hs : p.s ≠ 0 := by
    intro e
    have he := p.phase_unit
    simp [e] at he
  have hk' : ContDiffAt ℝ 1 (fun z : Params => -z.2.2⁻¹) (params p) := by
    fun_prop (disch := exact hk)
  have hs' : ContDiffAt ℝ 1 (fun z : Params => RotationJet.Angle.phase (Real.pi*h) / z.2.1)
      (params p) := by
    simp only [div_eq_mul_inv]
    exact contDiffAt_const.mul (contDiffAt_snd.fst.inv hs)
  have hi : ContDiffAt ℝ 1 (fun z : Params =>
      (RotationJet.Angle.phase (Real.pi*h) / z.2.1).im) (params p) :=
    Complex.imCLM.contDiff.contDiffAt.comp (params p) hs'
  exact ((((contDiffAt_const.mul (contDiffAt_const.add (hk'.pow 2))).mul hi).neg.div hk'
    (by simp [params,hk])).prodMk (hs'.prodMk hk'))

theorem Represented.small (H : Represented h v E₀) :
    ∃ (p : ℝ → Point) (K : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 E₀ ∧ LipschitzOnWith K p S ∧
      |(p E₀).k| ≤ 1 ∧ ∀ᶠ E in 𝓝 E₀, equiv (pos h (p E)) (v E) := by
  obtain ⟨p,K,S,hS,hp,hv⟩ := H
  rcases le_or_gt |(p E₀).k| 1 with hk|hk
  · exact ⟨p,K,S,hS,hp,hk,hv⟩
  have hn := abs_pos.mp (zero_lt_one.trans hk)
  have hc : ContinuousAt (params ∘ p) E₀ :=
    Stability.isom.continuous.continuousAt.comp (hp.continuousOn.continuousAt hS)
  have hu : ∀ᶠ E in 𝓝 E₀, (p E).k ≠ 0 := hc.snd.snd.eventually_ne hn
  obtain ⟨L,T,hT,hL⟩ := (dual_smooth h hn).exists_lipschitzOnWith
  let q (E : ℝ) := if ht : (p E).k ≠ 0 then D h (p E) ht else p E
  have he (E : ℝ) (ht : (p E).k ≠ 0) : q E = D h (p E) ht := dite_eq_left ht
  refine ⟨q,L*K,S ∩ (params ∘ p) ⁻¹' T ∩ {E | (p E).k ≠ 0},
    inter_mem (inter_mem hS (hc.preimage_mem_nhds hT)) hu,?_,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    rw [← Stability.isom.dist_eq,he _ hx.2,he _ hy.2,NNReal.coe_mul,mul_assoc]
    have hd := hp.dist_le_mul _ hx.1.1 _ hy.1.1
    rw [← Stability.isom.dist_eq] at hd
    exact (hL.dist_le_mul (params (p x)) hx.1.2 (params (p y)) hy.1.2).trans
      (mul_le_mul_of_nonneg_left hd L.coe_nonneg)
  · rw [he _ hn]
    change |-(p E₀).k⁻¹| ≤ 1
    rw [abs_neg,abs_inv]
    exact inv_le_one_of_one_le₀ hk.le
  filter_upwards [hu,hv] with E ht hw
  rw [he _ ht]
  exact (orbit_forward (orbit_D h ht)).symm.trans hw


end CriticalAMO.Winding
