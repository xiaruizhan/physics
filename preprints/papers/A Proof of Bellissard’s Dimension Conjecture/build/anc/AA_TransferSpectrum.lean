module

public import AA_TransferGrid
public import AA_HarperSpectrumBridge

/-! # Spectral equivalence at every step along a typical continued fraction

A bounded solution of either equation gives a bounded solution of
the other one. We use a compact fundamental interval independently
in each of the two directions of the lattice.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter MeasureTheory Set Metric
open Tangent (Mat)
open FrameSection (Vec)
open RealUpper
open scoped Topology Matrix.Norms.Elementwise

variable {h x : ℝ} {M N : ℂ → Mat}

private theorem compact_action {A : ℝ → Mat} (ha : Continuous A) (L C : ℝ) :
    ∃ K, ∀ y ∈ Icc 0 L, ∀ v : Vec, ‖v‖ ≤ C → ‖A y *ᵥ v‖ ≤ K := by
  have hc : Continuous (fun p : ℝ × Vec => A p.1 *ᵥ p.2) :=
    (ha.comp continuous_fst).matrix_mulVec continuous_snd
  obtain ⟨K,hk⟩ := (isCompact_Icc (a := (0:ℝ)) (b := L)).prod
    (isCompact_closedBall (0 : Vec) C) |>.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨K,fun y hy v hv => hk (y,v) ⟨hy,by simpa [mem_closedBall]⟩⟩

private theorem window {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∃ n : ℤ, y + n*a ∈ Icc 0 a := by
  obtain ⟨n,hn,-⟩ := existsUnique_add_zsmul_mem_Ico ha y 0
  rw [zsmul_eq_mul,zero_add] at hn
  exact ⟨n,hn.1,hn.2.le⟩

namespace Grid
variable (G : Grid h M N)

theorem forward (hm : SL M) (hu : BoundedAt h x M) :
    BoundedAt (Gauss.step h) (G.phase x) N := by
  obtain ⟨u,C,ho,hb,h0⟩ := hu
  obtain ⟨K,hk⟩ := compact_action G.cont_inv h C
  refine ⟨_,K,G.down_orbit x (u 0),fun m => ?_,?_⟩
  · obtain ⟨n,hn⟩ := window G.positive (x + m)
    rw [add_right_comm] at hn
    rw [G.lattice_inverse hm ho n m,norm_smul,norm_zpow,G.norm_sign,_root_.one_zpow,one_mul]
    exact hk _ hn (u n) (hb n)
  · intro he
    have hx := G.down_eq x (u 0) 0
    rw [he,mulVec_zero] at hx
    exact h0 hx.symm

theorem backward (hw : BoundedAt (Gauss.step h) (G.phase x) N) :
    BoundedAt h x M := by
  obtain ⟨w,C,ho,hb,h0⟩ := hw
  obtain ⟨K,hk⟩ := compact_action G.cont 1 C
  refine ⟨_,K,G.up_orbit x (w 0),fun n => ?_,?_⟩
  · obtain ⟨m,hm⟩ := window one_pos (x+n*h)
    rw [mul_one] at hm
    rw [G.lattice ho n m,norm_smul,norm_zpow,G.norm_sign,_root_.one_zpow,one_mul]
    exact hk _ hm (w m) (hb m)
  · intro he
    simp only [up,zpow_zero,one_smul,Int.cast_zero,zero_mul,add_zero] at he
    exact h0 (mulVec_injective_of_det_ne_zero (G.unit x).ne_zero
      (he.trans (mulVec_zero _).symm))

theorem phase_onto : Function.Surjective G.phase := by
  intro y
  exact ⟨(y-G.δ)*h,by rw [phase,mul_div_cancel_right₀ _ G.positive.ne',sub_add_cancel]⟩

theorem spectrum (G : Grid h M N) (hm : SL M) :
    Spectrum h M ↔ Spectrum (Gauss.step h) N := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,G.forward hm hx⟩
  · rintro ⟨y,hy⟩
    obtain ⟨x,rfl⟩ := G.phase_onto y
    exact ⟨_,G.backward hy⟩

end Grid
theorem Step.spectrum (H : Step h M N) (hh : 0 < h) (hm : SL M)
    (hn : SL N) (hp : Function.Periodic N 1) :
    Spectrum h M ↔ Spectrum (Gauss.step h) N := by
  obtain ⟨G⟩ := H.grid hh hn hp
  exact G.spectrum hm

/-- A real point of the finite chart. No choice of a global coordinate
or of a lift of the angle is used. -/
structure Point where
  e : ℝ
  s : ℂ
  k : ℝ
  phase_unit : ‖s‖ = 1
  surface : Surface e s k

def harper (E : ℝ) : Point := ⟨E,-1,0,by simp,by simp [Surface]⟩

namespace Point

def matrix (p : Point) := raw p.e p.s p.k

theorem sl (p : Point) : SL p.matrix := fun z =>
  PositiveCycle.det_laurent (z := id) (a := GaussianEnd.phase z)
    p.surface (GaussianEnd.phase_ne z)

theorem period (p : Point) : Function.Periodic p.matrix 1 := by
  intro z
  simp only [matrix,raw,GaussianEnd.phase_unit]

def spectral (h : ℝ) (p : Point) := Spectrum h p.matrix

theorem step_spectral {p q : Point} (H : Step h p.matrix q.matrix) (hh : 0 < h) :
    spectral h p ↔ spectral (Gauss.step h) q :=
  H.spectrum hh p.sl q.sl q.period

theorem exists_step (p : Point) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ q : Point, Step h p.matrix q.matrix ∧
      (spectral h p ↔ spectral (Gauss.step h) q) := by
  obtain ⟨e,s,k,hs,he,-,H⟩ := step p.phase_unit p.surface hh hd
  exact ⟨⟨e,s,k,hs,he⟩,H,step_spectral (p := p) (q := ⟨e,s,k,hs,he⟩) H hh⟩

end Point

def Chain (x : ℝ) (p : ℕ → Point) : Prop :=
  ∀ i : ℕ, Step (Gauss.step^[i] x) (p i).matrix (p (i+1)).matrix

theorem chain_exists (hx : ∀ i : ℕ, 0 < Gauss.step^[i] x ∧
    Gauss.SmallDivisor (Gauss.step^[i] x)) (q : Point) :
    ∃ p, p 0 = q ∧ Chain x p := by
  choose f hf using fun (i : ℕ) (p : Point) => p.exists_step (hx i).1 (hx i).2
  let p : ℕ → Point := Nat.rec (motive := fun _ => Point) q f
  have hs (i : ℕ) : p (i + 1) = f i (p i) := rfl
  refine ⟨p,rfl,fun i => ?_⟩
  rw [hs]
  exact (hf i (p i)).1

theorem Chain.equivalence {p : ℕ → Point} (H : Chain x p)
    (hx : ∀ i : ℕ, 0 < Gauss.step^[i] x) (i : ℕ) :
    Point.spectral x (p 0) ↔ Point.spectral (Gauss.step^[i] x) (p i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Point.step_spectral (H i) (hx i))

theorem ae_harper_chain : ∀ᵐ x ∂frequencies, ∀ E : ℝ,
    ∃ p, p 0 = harper E ∧ Chain x p ∧
      ∀ i : ℕ, E ∈ energies x ↔ Point.spectral (Gauss.step^[i] x) (p i) := by
  filter_upwards [ae_good_tails,ae_irrational_frequency] with x hx hi E
  obtain ⟨p,h₀,hp⟩ := chain_exists hx (harper E)
  refine ⟨p,h₀,hp,fun i => ?_⟩
  rw [← hp.equivalence (fun i => (hx i).1) i,h₀]
  exact harper_spectrum hi E

end CriticalAMO.Monodromy
