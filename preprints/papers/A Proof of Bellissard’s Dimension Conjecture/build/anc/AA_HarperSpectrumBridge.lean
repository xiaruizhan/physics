module

public import AA_BoundedOrbit
public import AA_HarperBounded

/-! # The full-line Harper slice of the monodromy spectrum

At the phase θ the state vector is (u n, u (n−1)). Two adjacent
zero values force a zero solution on the whole line, so a fixed
phase is enough for passing between scalars and vectors.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Harper RealUpper
open FrameSection (Vec)
open GaussianEnd (phase)
open Tangent (c0 p0 q0)

theorem harper_raw (α θ E : ℝ) (n : ℤ) :
    raw E (-1) 0 ((θ + n*α : ℝ) : ℂ) = !![(E : ℂ) - V α θ n, -1; 1, 0] := by
  have hv : V α θ n = phase ((θ + n*α : ℝ) : ℂ) + (phase ((θ + n*α : ℝ) : ℂ))⁻¹ := by
    rw [V, add_comm ((n : ℝ)*α) θ, phase]
    push_cast
    rw [Complex.cos, neg_mul, Complex.exp_neg]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0,hv]
  ring

theorem harper_orbit (α θ E : ℝ) (u : ℤ → Vec) :
    Orbit α θ (raw E (-1) 0) u ↔
      Solves α θ E (fun n => u n 0) ∧ ∀ n, u n 1 = u (n-1) 0 := by
  have rows (n : ℤ) :
      u (n+1) = raw E (-1) 0 ((θ + n*α : ℝ) : ℂ) *ᵥ u n ↔
      u (n+1) 0 = ((E : ℂ) - V α θ n) * u n 0 - u n 1 ∧ u (n+1) 1 = u n 0 := by
    rw [harper_raw]
    simp [funext_iff, Fin.forall_fin_two, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
  unfold Orbit
  simp_rw [rows]
  constructor
  · intro h
    have h₁ (n : ℤ) : u n 1 = u (n-1) 0 := by simpa using (h (n-1)).2
    refine ⟨fun n => ?_,h₁⟩
    dsimp only
    rw [(h n).1,h₁]
    ring
  · rintro ⟨hs,h₁⟩ n
    refine ⟨?_,by simp [h₁]⟩
    rw [h₁]
    linear_combination hs n

private theorem zero_pair {α θ E : ℝ} {u : ℤ → ℂ} (hs : Solves α θ E u)
    (h₀ : u 0 = 0) (h₁ : u (0-1) = 0) (j : ℤ) : u j = 0 ∧ u (j-1) = 0 := by
  induction j using Int.induction_on with
  | zero => exact ⟨h₀,h₁⟩
  | succ n ih =>
    refine ⟨?_,by simpa using ih.1⟩
    simpa [ih.1,ih.2] using hs n
  | pred n ih =>
    refine ⟨ih.2,?_⟩
    simpa [ih.1,ih.2] using hs (-(n : ℤ)-1)

theorem harper_boundedAt (α θ E : ℝ) :
    HasBounded α θ E ↔ BoundedAt α θ (raw E (-1) 0) := by
  constructor
  · rintro ⟨u,C,hs,hb,j,hj⟩
    let v : ℤ → Vec := fun n => ![u n,u (n-1)]
    refine ⟨v,C,(harper_orbit α θ E v).mpr ⟨hs,fun _ => rfl⟩,fun n => ?_,?_⟩
    · apply (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hb n))).mpr
      intro i
      fin_cases i
      · exact hb n
      · exact hb (n-1)
    · intro h
      exact hj (zero_pair hs (congrFun h 0) (congrFun h 1) j).1
  · rintro ⟨v,C,hv,hb,h₀⟩
    obtain ⟨hs,h₁⟩ := (harper_orbit α θ E v).mp hv
    refine ⟨fun n => v n 0,C,hs,fun n => (norm_le_pi_norm _ 0).trans (hb n),?_⟩
    by_contra! h
    apply h₀
    ext i
    fin_cases i
    · exact h 0
    · exact (h₁ 0).trans (h (0-1))

theorem harper_phaseSpectrum (α E : ℝ) :
    PhaseSpectrum α E ↔ Spectrum α (raw E (-1) 0) := by
  simp only [phaseSpectrum_iff_bounded, Spectrum, harper_boundedAt]

theorem harper_spectrum {α : ℝ} (hα : Irrational α) (E : ℝ) :
    E ∈ energies α ↔ Spectrum α (raw E (-1) 0) := by
  simp only [energies_iff_bounded hα, Spectrum, harper_boundedAt]

end CriticalAMO.Monodromy
