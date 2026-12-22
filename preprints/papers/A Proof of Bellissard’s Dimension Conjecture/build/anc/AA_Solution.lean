module

public import AA_ActualPlane
public import AA_WindingReduction
public import AA_DirectReduction

/-! # Almost-sure constancy for the spectrum of the critical almost Mathieu operator -/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set MeasureTheory LabelLattice
open scoped ENNReal

namespace Winding

theorem geometry : ∀ᵐ ω ∂frequencies, Nonempty (GeometricData ω) := by
  obtain ⟨L,hc,hL⟩ := actual_label
  have hl (h : ℝ) (hh : h ∈ Ioo (0:ℝ) 1) : PhysicalLabel (L h) h ∧
      Continuous (L h) ∧ L h 0 = 0 ∧ (∀ p, |L h p - (p.1 + h*p.2)| ≤ 4) := by
    have ht : h ∈ Ico (0:ℝ) 1 := ⟨hh.1.le,hh.2⟩
    obtain ⟨ha,hb,he,hf⟩ := hL h ht
    refine ⟨⟨ha,fun p hp => he p ⟨hp.1,abs_le.mp hp.2.1⟩⟩,?_,hb,fun p => ?_⟩
    · exact hc.comp_continuous (f := fun p : P => (h,p)) (continuous_const.prodMk continuous_id) fun _ => ⟨ht,trivial⟩
    rw [sub_add_eq_sub_sub]
    exact hf p
  filter_upwards [Gauss.ae_typical,Monodromy.ae_good_tails] with ω ht hd
  let r := Gauss.ratios ω
  have hprop (i : ℕ) := hl (r i) (ht.1 i).1
  have he (i : ℕ) :
      ∃ F, Step F (L (r i)) (L (r (i+1))) (r i) (r (i+1)) (Gauss.digitPath ω i) 4 ∧
        HeightLift (r i) F ∧ GraphLift (r i) (r (i+1)) F ∧ RegularLift (r i) (r (i+1)) F := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hprop i
    obtain ⟨h₁',h₂',h₃',h₄'⟩ := hprop (i+1)
    have hr : r (i+1) = Gauss.step (r i) := Function.iterate_succ_apply' _ _ _
    rw [hr] at h₁' h₂' h₃' h₄' ⊢
    exact actual_step (ht.1 i).1 (ht.1 i).2.1 (hd i).2 h₁ h₁' h₂ h₂' h₃ h₃' h₄ h₄'
  choose F hF using he
  exact ⟨⟨F,fun i => L (r i),4,fun i => (hF i).1,fun i => (hprop i).1,
    fun i => (hF i).2.1,fun i => (hF i).2.2.1,fun i => (hF i).2.2.2⟩⟩

end Winding

theorem bellissard : Bellissard :=
  Distortion.bellissard_of_crossing (Winding.w12_of_geometry Winding.geometry)

theorem bellissard_all_phases :
    ∃ c : ℝ≥0∞, ∀ᵐ α ∂(volume.restrict (Ioo (0:ℝ) 1)), ∀ θ : ℝ,
      dimH (spectrum ℂ (phaseH α θ)) = c :=
  bellissard_iff_all_phases.mp bellissard

end CriticalAMO
