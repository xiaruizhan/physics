module

public import AA_BoundedState

/-! # Spectral membership via a nonzero bounded full-line solution

The forward implication can change the phase: the normalized states
come from recentering locally good windows. The converse holds at the
given phase and does not require a distinguished nonzero site.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper

def HasBounded (α θ E : ℝ) : Prop :=
  ∃ (u : ℤ → ℂ) (C : ℝ), Solves α θ E u ∧ (∀ n, ‖u n‖ ≤ C) ∧ ∃ j, u j ≠ 0

theorem HasBounded.mem {α θ E : ℝ} (h : HasBounded α θ E) :
    E ∈ spectrum ℝ (phaseH α θ) := by
  obtain ⟨u,C,hu,hb,j,hj⟩ := h
  exact mem_of_bounded hu hb hj

theorem phaseSpectrum_iff_bounded (α E : ℝ) :
    PhaseSpectrum α E ↔ ∃ θ, HasBounded α θ E := by
  constructor
  · intro h
    obtain ⟨p,hp,h0,hu⟩ := (phaseSpectrum_iff α E).mp h
    exact ⟨p.1,p.2,2,hu,hp.2,0,h0.trans_ne one_ne_zero⟩
  · rintro ⟨θ,h⟩
    exact ⟨θ,h.mem⟩

theorem energies_iff_bounded {α : ℝ} (hα : Irrational α) (E : ℝ) :
    E ∈ energies α ↔ ∃ θ, HasBounded α θ E := by
  rw [energies_iff hα, ← phaseSpectrum_iff, phaseSpectrum_iff_bounded]

end CriticalAMO.Harper
