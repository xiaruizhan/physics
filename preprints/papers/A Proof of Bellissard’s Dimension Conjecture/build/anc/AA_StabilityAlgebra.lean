module

public import AA_StabilityUniform

/-! # Composition rules for local estimates -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {p : Point} {z : ℂ} {f : Point → ℂ → E}

theorem Local.smooth (a : Local p z f) {u : E → G} (hu : ContDiffAt ℝ 1 u (f p z)) :
    Local p z (fun q w => u (f q w)) := by
  obtain ⟨_,_,hs,hl⟩ := hu.exists_lipschitzOnWith
  exact a.apply hs hl

theorem cdMat {f : E → Mat} {x : E}
    (h : ∀ i j, ContDiffAt ℝ 1 (fun w => f w i j) x) :
    ContDiffAt ℝ 1 f x := by
  change ContDiffAt ℝ 1 (fun w => (f w : Fin 2 → Fin 2 → ℂ)) x
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => h i j

theorem cdEntry {f : E → Mat} {x : E} (h : ContDiffAt ℝ 1 f x)
    (i j : Fin 2) : ContDiffAt ℝ 1 (fun w => f w i j) x := by
  change ContDiffAt ℝ 1 (fun w => (f w : Fin 2 → Fin 2 → ℂ)) x at h
  exact contDiffAt_pi.mp (contDiffAt_pi.mp h i) j

theorem cdMul (x : Mat × Mat) : ContDiffAt ℝ 1 (fun y : Mat × Mat => y.1 * y.2) x := by
  apply cdMat
  intro i j
  have a := cdEntry (contDiffAt_fst (p := x) (𝕜 := ℝ) (n := 1))
  have b := cdEntry (contDiffAt_snd (p := x) (𝕜 := ℝ) (n := 1))
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((a i 0).mul (b 0 j)).add ((a i 1).mul (b 1 j))

variable {A B : Point → Family} {u : Point → ℂ → ℂ}

theorem Local.mul (a : Local p z A) (b : Local p z B) :
    Local p z (fun q w => A q w * B q w) := (a.pair b).smooth (cdMul _)

theorem Local.sub (a : Local p z A) (b : Local p z B) :
    Local p z (fun q w => A q w - B q w) :=
  (a.pair b).smooth (u := fun y => y.1 - y.2) (by fun_prop)

theorem Local.smul (a : Local p z u) (b : Local p z A) :
    Local p z (fun q w => u q w • A q w) := by
  apply (a.pair b).smooth (u := fun y => y.1 • y.2)
  exact cdMat (fun i j => contDiffAt_fst.mul (cdEntry contDiffAt_snd i j))

theorem cdAdj (x : Mat) : ContDiffAt ℝ 1 adj x := by
  have h : ContDiffAt ℝ 1 (fun y : Mat => y) x := contDiffAt_id
  apply cdMat
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adj,Matrix.adjugate_fin_two]
  exacts [cdEntry h 1 1,(cdEntry h 0 1).neg,(cdEntry h 1 0).neg,cdEntry h 0 0]

theorem Local.rev (a : Local p z A) : Local p z (fun q w => adj (A q w)) :=
  a.smooth (cdAdj _)

end CriticalAMO.Stability
