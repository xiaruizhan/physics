module

public import AA_W1Orbit
public import AA_StabilityLocal
public import AA_WindingPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local finite-chart representatives for the winding construction -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Decode CriticalAMO.Orientation
open Monodromy (Point)
open scoped NNReal Topology Stability

def Represented (h : ℝ) (v : ℝ → P) (E₀ : ℝ) : Prop :=
  ∃ (p : ℝ → Point) (K : ℝ≥0) (S : Set ℝ), S ∈ 𝓝 E₀ ∧ LipschitzOnWith K p S ∧
    ∀ᶠ E in 𝓝 E₀, equiv (pos h (p E)) (v E)

def RegularLift (h h' : ℝ) (F : P → P) : Prop :=
  ∀ (v : ℝ → P) (E₀ : ℝ), Continuous v → Represented h v E₀ → Represented h' (F ∘ v) E₀

variable {h E₀ : ℝ} {p q : Point}

theorem source_cell (E : ℝ) : (parameter E,(0:ℝ)) ∈ cell :=
  ⟨⟨(parameter_mem E).1.le,(parameter_mem E).2.le⟩,by norm_num,fun _ => parameter_mem E⟩

theorem source_params (h E : ℝ) :
    params (point h (parameter E,0) (source_cell E)) = (E,1,0) := by
  have hy : |(parameter E,(0:ℝ)).2| ≤ 1/4 := by norm_num
  have he : energy (parameter E,0) = E := source_parameter E
  simp [params,point,physical_center hy,phase_center hy,untwisted,he,
    coupling,RotationJet.Energy.phase,RotationJet.Energy.r]

theorem initial_regular (h E₀ : ℝ) : Represented h (fun E => (parameter E,0)) E₀ := by
  refine ⟨fun E => point h (parameter E,0) (source_cell E),1,univ,univ_mem,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul (fun x _ y _ => ?_)
    rw [← Stability.isom.dist_eq,source_params,source_params]
    simp [Prod.dist_eq]
  · refine Eventually.of_forall (fun E => ?_)
    rw [pos_point]
    exact ⟨0,.inl (by simp [embed])⟩

variable {G : ℕ → P → P} {A : ℕ → P → ℝ} {C ω : ℝ}

theorem Chain.regular (H : Chain G A (Gauss.ratios ω) (Gauss.digitPath ω) C)
    (hr : ∀ n, RegularLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n))
    (n : ℕ) (E₀ : ℝ) :
    Represented (Gauss.ratios ω n) (arc G n ∘ parameter) E₀ := by
  induction n with
  | zero => exact initial_regular _ _
  | succ n ih =>
    apply hr n _ E₀ _ ih
    exact (H.continuous n).comp (show Continuous parameter by unfold parameter; fun_prop)


end CriticalAMO.Winding
