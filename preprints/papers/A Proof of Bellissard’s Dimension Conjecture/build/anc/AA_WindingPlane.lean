module

public import AA_WindingGraph
public import AA_WindingReflect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Backward spectral transmission through the whole normalized prefix -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Distortion
open Monodromy (Point Spectrum)

/-- Spectral in some centered finite signed chart. -/
def PlaneSpectrum (h : ℝ) (p : P) : Prop :=
  ∃ (q : P) (hq : q ∈ cell) (j : Z), p = q + embed j ∧ Point.spectral h (point h q hq)

variable {F : P → P} {L M : P → ℝ} {h C E : ℝ} {N : ℕ} {p q : P}

private theorem int_zero {i : ℤ} (hi : |(i:ℝ)| < 1) : i = 0 :=
  Int.abs_lt_one_iff.mp (by exact_mod_cast hi)

theorem not_lattice (hp : p ∈ cell) (j : Z) : p ≠ embed j := by
  rintro rfl
  have hj : |(j.2:ℝ)| ≤ 1/2 := hp.2.1
  have h₂ : j.2 = 0 := int_zero (by linarith)
  have h₁ : (j.1:ℝ) ∈ Ioo (0:ℝ) 1 := hp.2.2 (by simp [embed,h₂])
  have hz : j.1 = 0 := int_zero (by rw [abs_of_pos h₁.1]; exact h₁.2)
  exact h₁.1.ne (by simp [hz])

theorem finite_cell (hp : ∀ j, p ≠ embed j) : ∃ q ∈ cell, ∃ j, p = q + embed j := by
  let i := ⌊p.1⌋
  let m := ⌊p.2+1/2⌋
  let q : P := (Int.fract p.1, p.2-m)
  have he : p = q + embed (i,m) := by
    ext <;> simp [q,i,embed,Int.fract_add_floor]
  have hx : q.1 ∈ Ico (0:ℝ) 1 := ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
  have hy : |q.2| ≤ 1/2 := by
    change |p.2 - (⌊p.2+1/2⌋:ℤ)| ≤ 1/2
    exact abs_le.mpr (by constructor <;>
      linarith [Int.floor_le (p.2+1/2),Int.lt_floor_add_one (p.2+1/2)])
  refine ⟨q,⟨⟨hx.1,hx.2.le⟩,hy,fun hz => ⟨hx.1.lt_of_ne ?_,hx.2⟩⟩,(i,m),he⟩
  intro h₀
  have hq : q = 0 := Prod.ext h₀.symm hz
  exact hp (i,m) (by rw [he,hq,zero_add])

private theorem reduce_sub {a b : P} {i j : Z}
    (he : a + embed i = b + embed j) : a = b + embed (j-i) := by
  rw [show embed (j-i) = embed j - embed i by ext <;> simp [embed],← add_sub_assoc,← he,
    add_sub_cancel_right]

theorem Step.backward (H : Step F L M h (Gauss.step h) N C) (hg : GraphLift h (Gauss.step h) F)
    (hs : PlaneSpectrum (Gauss.step h) (F p)) : PlaneSpectrum h p := by
  obtain ⟨q,hq,j,he,hs⟩ := hs
  have hf : ∀ i, p ≠ embed i := by
    intro i hi
    have hm := H.lattice 0 i
    rw [zero_add,H.zero,zero_add,← hi] at hm
    have hv := reduce_sub (a := q) (b := 0) (i := j) (j := LabelLattice.step N i)
      (by rw [zero_add,← he,hm])
    rw [zero_add] at hv
    exact not_lattice hq _ hv
  obtain ⟨z,hz,i,hi⟩ := finite_cell hf
  rw [hi,H.lattice] at he
  exact ⟨z,hz,i,hi,(hg.spectral H.range.1 hz hq (reduce_sub he)).mpr hs⟩

theorem parameter_mem (E : ℝ) : parameter E ∈ Ioo (0:ℝ) 1 := by
  have h₁ : -(1/2) < Real.arctan E / Real.pi :=
    (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.neg_pi_div_two_lt_arctan E])
  have h₂ : Real.arctan E / Real.pi < 1/2 :=
    (div_lt_iff₀ Real.pi_pos).mpr (by linarith [Real.arctan_lt_pi_div_two E])
  unfold parameter
  constructor <;> linarith

theorem source_parameter (E : ℝ) : sourceEnergy (parameter E) = E := by
  have ha : angle (parameter E,0) = Real.arctan E := by
    simp only [angle,cap,mul_zero,Real.sin_zero,abs_zero,zero_div,Real.arctan_zero,sub_zero]
    unfold parameter
    field_simp
    ring
  rw [sourceEnergy,energy,ha,Real.tan_arctan]

theorem center_matrix (hp : p ∈ cell) (hy : |p.2| ≤ 1/4) :
    (point h p hp).matrix = chartMatrix (energy p) (coupling p.2) := by
  change RealUpper.raw (physical h p) (phase h p) (coupling p.2) = _
  rw [physical_center hy,phase_center hy]
  rfl

theorem source_spectrum (hi : Irrational h)
    (hs : PlaneSpectrum h (parameter E,0)) : E ∈ energies h := by
  obtain ⟨q,hq,j,he,hs⟩ := hs
  have hx : parameter E = q.1 + j.1 := congrArg Prod.fst he
  have hy : (0:ℝ) = q.2 + j.2 := congrArg Prod.snd he
  obtain ⟨hl,hu⟩ := parameter_mem E
  have hj : j.1 = 0 := int_zero (abs_lt.mpr (by constructor <;> linarith [hq.1.1,hq.1.2]))
  have hk : j.2 = 0 := int_zero (abs_lt.mpr (by constructor <;> linarith [abs_le.mp hq.2.1]))
  have hq' : q = (parameter E,0) := by
    rw [hj,Int.cast_zero,add_zero] at hx
    rw [hk,Int.cast_zero,add_zero] at hy
    exact Prod.ext hx.symm hy.symm
  subst q
  have ht := spectrum_coord (p := point h (parameter E,0) hq) (q := Monodromy.harper E) h
  apply (Monodromy.harper_spectrum hi E).mpr
  apply (ht ?_).mp hs
  have h₀ : physical h (parameter E,0) = E :=
    (physical_center (by norm_num)).trans (source_parameter E)
  simp [Monodromy.Exterior.coord,point,Monodromy.harper,h₀,coupling]

variable {G : ℕ → P → P} {A : ℕ → P → ℝ} {ω : ℝ}

theorem Chain.backward (H : Chain G A (Gauss.ratios ω) (Gauss.digitPath ω) C)
    (hg : ∀ n, GraphLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n)) (hi : Irrational ω)
    (n : ℕ) (hs : PlaneSpectrum (Gauss.ratios ω n) (arc G n (parameter E))) : E ∈ energies ω := by
  induction n with
  | zero => exact source_spectrum hi hs
  | succ n ih =>
    have hr : Gauss.ratios ω (n+1) = Gauss.step (Gauss.ratios ω n) := Function.iterate_succ_apply' _ _ _
    have h₁ := H n
    have h₂ := hg n
    rw [hr] at h₁ h₂ hs
    exact ih (h₁.backward h₂ hs)

theorem Chain.reflect (H : Chain G A (Gauss.ratios ω) (Gauss.digitPath ω) C)
    (hg : ∀ n, GraphLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n)) (hi : Irrational ω)
    (n : ℕ) (j : Z) (hE : E ∈ domain G n j)
    (hs : Spectrum (Gauss.ratios ω (n+1)) (chartMatrix (outputEnergy G n j E)
      (outputCoupling G n j E))) : E ∈ energies ω := by
  let q := output G n j (parameter E)
  have hq : q ∈ window (1/100) := hE
  have hx : q.1 ∈ Icc (1/100:ℝ) (99/100) := hq.1
  have hy : |q.2| ≤ 1/100 := hq.2
  have hc : q ∈ cell := by
    obtain ⟨hl,hu⟩ := hx
    exact ⟨⟨by linarith,by linarith⟩,by linarith,fun _ => ⟨by linarith,by linarith⟩⟩
  apply H.backward hg hi (n+1)
  refine ⟨q,hc,j,?_,?_⟩
  · exact (sub_add_cancel _ _).symm
  · rw [Point.spectral,center_matrix hc (by linarith)]
    exact hs

theorem Chain.signedChart (H : Chain G A (Gauss.ratios ω) (Gauss.digitPath ω) C)
    (hg : ∀ n, GraphLift (Gauss.ratios ω n) (Gauss.ratios ω (n+1)) (G n)) (hi : Irrational ω)
    (n : ℕ) (j : Z) (he : LocallyLipschitzOn (domain G n j) (outputEnergy G n j))
    (hk : LocallyLipschitzOn (domain G n j) (outputCoupling G n j)) :
    SignedChart G n j (Gauss.ratios ω (n+1)) ω :=
  ⟨he,hk,fun _ hE => H.reflect hg hi n j hE⟩

end CriticalAMO.Winding
