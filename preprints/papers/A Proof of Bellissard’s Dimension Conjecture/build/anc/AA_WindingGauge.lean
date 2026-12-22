module

public import AA_W3Gauge
public import AA_TransferSpectrum
public import AA_ChartHalfShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounded solutions under the signed and reciprocal chart changes -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Matrix RealWinding Monodromy RealUpper
open Tangent (Mat)
open FrameSection (Vec)
open Complex (I)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h δ : ℝ} {M N : ℂ → Mat} {A : ℝ → Mat} {s : ℂ}

private theorem periodic_bound (ha : Continuous A) (hp : Function.Periodic A 2) (C : ℝ) :
    ∃ K : ℝ, ∀ x : ℝ, ∀ v : Vec, ‖v‖ ≤ C → ‖A x *ᵥ v‖ ≤ K := by
  have hc : Continuous (fun p : ℝ × Vec => A p.1 *ᵥ p.2) :=
    (ha.comp continuous_fst).matrix_mulVec continuous_snd
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).prod
    (isCompact_closedBall (0 : Vec) C) |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨K,fun x v hv => ?_⟩
  obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ico (by norm_num : (0:ℝ)<2) x 0
  rw [zero_add] at hn
  rw [← hp.zsmul n x]
  exact hk (x+n • (2:ℝ),v) ⟨⟨hn.1,hn.2.le⟩,by simpa [Metric.mem_closedBall]⟩

theorem gauge_spectrum (ha : Continuous A) (hp : Function.Periodic A 2) (hd : ∀ x, (A x).det ≠ 0)
    (hs : ‖s‖ = 1)
    (he : ∀ x : ℝ, N (x + δ : ℝ) * A x = s • (A (x+h) * M x)) :
    Spectrum h M → Spectrum h N := by
  rintro ⟨x,u,C,ho,hb,h₀⟩
  obtain ⟨K,hK⟩ := periodic_bound ha hp C
  let v := fun n : ℤ => s^n • (A (x+n*h) *ᵥ u n)
  have hsn : s ≠ 0 := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  refine ⟨x+δ,v,K,?_,?_,?_⟩
  · intro n
    unfold v
    rw [show x + δ + n*h = x + n*h + δ by ring,
      show x + ((n+1:ℤ):ℝ)*h = x+n*h+h by push_cast; ring,
      ho,mulVec_mulVec,mulVec_smul,mulVec_mulVec,he,smul_mulVec,smul_smul,zpow_add₀ hsn,zpow_one]
  · intro n
    unfold v
    rw [norm_smul,norm_zpow,hs,_root_.one_zpow,one_mul]
    exact hK _ _ (hb n)
  · simp only [v,zpow_zero,one_smul,Int.cast_zero,zero_mul,add_zero]
    exact fun ht => h₀ (mulVec_injective_of_det_ne_zero (hd x) (ht.trans (mulVec_zero _).symm))

/-- The covering involution is a constant conjugacy. -/
theorem spectrum_flip (e k : ℝ) (s : ℂ) :
    Spectrum h (raw e s k) ↔ Spectrum h (raw e (-s) (-k)) := by
  have hf (a b : ℝ) (u : ℂ) :
      Spectrum h (raw a (-u) (-b)) → Spectrum h (raw a u b) := by
    refine gauge_spectrum (δ := 0) (A := fun _ => Recip.Z) (s := 1) continuous_const
      (fun _ => rfl) (fun _ => by simp [Recip.Z,det_fin_two]) (by simp) ?_
    intro x
    rw [add_zero,one_smul,raw,raw,Complex.ofReal_neg,mul_neg]
    exact Recip.transfer_neg _ _ _ _
  exact ⟨by simpa only [neg_neg] using hf e (-k) (-s),hf e k s⟩

/-- The horizontal involution translates phase and alternates signs
of the bounded solution. -/
theorem spectrum_J (e k : ℝ) (s : ℂ) :
    Spectrum h (raw e s k) ↔ Spectrum h (raw (-e) (-s) k) := by
  have hf (a b : ℝ) (u : ℂ) :
      Spectrum h (raw a u b) → Spectrum h (raw (-a) (-u) b) := by
    refine gauge_spectrum (δ := -(1/2)) (A := fun _ => 1) (s := -1) continuous_const
      (fun _ => rfl) (fun _ => by simp) (by simp) ?_
    intro x
    rw [mul_one,one_mul,neg_one_smul,← sub_eq_add_neg,Complex.ofReal_sub,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,raw,raw,
      ChartChoice.phase_sub_half]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LaurentEnd.transfer,ConePairing.laurent,Tangent.c0,Tangent.p0,Tangent.q0] <;> ring
  exact ⟨hf e k s,by simpa only [neg_neg] using hf (-e) k (-s)⟩

namespace Inversion
open Recip ChartTransition

variable {k : ℝ} {p q : Point}

theorem forward (hk : p.k ≠ 0) (hs : q.s = turn h / p.s) (ht : q.k = -p.k⁻¹) :
    Point.spectral h p → Point.spectral h q := by
  have hsn : q.s ≠ 0 := norm_ne_zero_iff.mp (q.phase_unit.trans_ne one_ne_zero)
  have htn : (I*q.k:ℂ) ≠ 0 := by simp [ht,hk]
  have he : (q.e:ℂ) = nextE (turn h) p.s (I*p.k) := by
    rw [next_energy,(surface_iff hsn htn).mp q.surface,hs,ht]
    simp [ChartTransition.energy,nextS,nextT,_root_.mul_inv_rev,div_eq_mul_inv]
    ring
  obtain ⟨u,hu,hu'⟩ := choose_phase hk p.phase_unit (turn_unit h)
  let A := fun x => wire p.k (u*(turn x)⁻¹)
  have hc : Continuous A := by
    have hz : Continuous (fun x => u*(turn x)⁻¹) := by
      exact continuous_const.mul ((show Continuous turn by unfold turn; fun_prop).inv₀ turn_ne)
    unfold A
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [wire]
      <;> fun_prop
  have hp : Function.Periodic A 2 := by
    intro x
    unfold A
    rw [show x+2 = x+1+1 by ring,turn_one,turn_one,neg_neg]
  have hd (x : ℝ) : (A x).det ≠ 0 := by
    have h₀ : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    simp [A,wire,det_fin_two,hk,h₀,turn_ne]
  refine gauge_spectrum (M := p.matrix) (N := q.matrix) (δ := -(h/2)) (s := 1)
    hc hp hd (by simp) ?_
  intro x
  rw [one_smul,Point.matrix,Point.matrix,raw,raw,ht,hs,shifted,phase_turn,he,
    Complex.ofReal_neg,Complex.ofReal_inv]
  unfold A
  rw [turn_add,mul_comm (turn x) (turn h)]
  exact wire_transfer hk (turn_unit h) p.phase_unit (turn_unit x) p.surface hu'

theorem spectrum (hk : p.k ≠ 0) (hs : q.s = turn h / p.s) (ht : q.k = -p.k⁻¹) :
    Point.spectral h p ↔ Point.spectral h q := by
  have hp : p.s ≠ 0 := norm_ne_zero_iff.mp (p.phase_unit.trans_ne one_ne_zero)
  exact ⟨forward hk hs ht,forward (by simp [ht,hk]) (by rw [hs]; field_simp [turn_ne])
    (by simp [ht])⟩

end Inversion

end CriticalAMO.Winding
