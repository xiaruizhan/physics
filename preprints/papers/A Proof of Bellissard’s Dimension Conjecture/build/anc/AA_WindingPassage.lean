module

public import AA_WindingLocal
public import AA_OrdinaryPassage

/-! # Passing local representatives through a genuine ordinary branch -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Decode CriticalAMO.Orientation
open Monodromy (Point)
open scoped NNReal Topology Stability

variable {h h' C : ℝ} {N : ℕ} {F : P → P} {L M : P → ℝ} {E₀ : ℝ} {v : ℝ → P}

theorem Step.preserves (H : Step F L M h h' N C) (ho : ∀ x, F (-x) = -F x)
    (x y : P) (he : equiv x y) : equiv (F x) (F y) := by
  obtain ⟨j,hj|hj⟩ := he
  · exact ⟨step N j,.inl (by rw [hj,H.lattice])⟩
  exact ⟨step N j,.inr (by rw [hj,H.lattice,ho])⟩

theorem J_isometry : Isometry Decode.J := by
  refine Isometry.of_dist_eq (fun x y => ?_)
  rw [← Stability.isom.dist_eq,← Stability.isom.dist_eq x y]
  simp [params,Decode.J,Prod.dist_eq]

private theorem ordinary_rep (H : Represented h v E₀)
    (ha : ∀ p, ∃ q, Stability.Passage h p q ∨ Stability.Passage h (Decode.J p) q) :
    ∃ (p : ℝ → Point) (K : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 E₀ ∧ LipschitzOnWith K p S ∧
      (∀ᶠ E in 𝓝 E₀, equiv (pos h (p E)) (v E)) ∧ ∃ q, Stability.Passage h (p E₀) q := by
  obtain ⟨p,K,S,hS,hp,hv⟩ := H
  obtain ⟨q,hq|hq⟩ := ha (p E₀)
  · exact ⟨p,K,S,hS,hp,hv,q,hq⟩
  refine ⟨Decode.J ∘ p,K,S,hS,?_,?_,q,hq⟩
  · refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [Function.comp_apply,Function.comp_apply,J_isometry.dist_eq]
    exact hp.dist_le_mul x hx y hy
  filter_upwards [hv] with E he
  exact (orbit_forward (orbit_J h (p E))).symm.trans he

theorem regular_of_passage
    (ha : ∀ p, ∃ q, Stability.Passage h p q ∨ Stability.Passage h (Decode.J p) q)
    (hn : ∀ p q, Stability.Passage h p q → ∃ f : Point → Point, f p = q ∧
      (∃ (K : ℝ≥0) (S : Set Point), S ∈ 𝓝 p ∧ LipschitzOnWith K f S) ∧
      ∀ᶠ x in 𝓝 p, Stability.Passage h x (f x))
    (hg : ∀ p q, Stability.Passage h p q → equiv (F (pos h p)) (pos h' q))
    (ho : ∀ x y, equiv x y → equiv (F x) (F y)) : RegularLift h h' F := by
  intro v E₀ _ H
  obtain ⟨p,K,S,hS,hp,hv,q,hq⟩ := ordinary_rep H ha
  obtain ⟨f,_,⟨B,T,hT,hf⟩,ht⟩ := hn _ _ hq
  have hc : ContinuousAt p E₀ := hp.continuousOn.continuousAt hS
  refine ⟨f ∘ p,B*K,S ∩ p ⁻¹' T,inter_mem hS (hc.preimage_mem_nhds hT),?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [NNReal.coe_mul,mul_assoc]
    exact (hf.dist_le_mul (p x) hx.2 (p y) hy.2).trans
      (mul_le_mul_of_nonneg_left (hp.dist_le_mul x hx.1 y hy.1) B.coe_nonneg)
  filter_upwards [hv,hc.eventually ht] with E he hm
  exact (hg _ _ hm).symm.trans (ho _ _ he)


end CriticalAMO.Winding
