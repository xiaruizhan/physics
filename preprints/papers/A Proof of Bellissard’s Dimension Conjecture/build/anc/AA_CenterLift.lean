module

public import AA_CenterOrbit
public import AA_CenterCrossing
public import AA_CenterSpectrum

/-! # Simultaneous lift of the whole irrational spectrum without selecting a foliation -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Set Filter Chambers Monodromy RotationJet
open scoped Topology NNReal

variable {δ C ε α ω : ℝ} {L : ℝ≥0} {r : ℕ → ℝ} {q : ℕ → ℕ}

/-- The spectral direction needed from the finite prefix. No smoothness,
injectivity, or measurable selection of intersections is used here. -/
def Crossing.reflects (P : Crossing δ) (α ω : ℝ) : Prop :=
  ∀ z ∈ P.J, Spectrum α (chartMatrix (P.e z) (P.k z)) → z ∈ energies ω

theorem follow {E : ℝ} (M : ∀ n, Sheets (r n) (q n) L)
    (hα : Irrational α) (hr : Tendsto r atTop (𝓝 α))
    (hq : ∀ n, 0 < q n) (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n))
    (hE : E ∈ energies α) :
    ∃ i : ∀ n, Labels (r n) (q n), Tendsto (fun n => (M n).graph (i n) 0) atTop (𝓝 E) := by
  obtain ⟨e,he,hc⟩ := (energies_iff_center_limit hα hr hq hη).mp hE
  choose i hi using fun n => label (M n) (hc n)
  exact ⟨i,he.congr (fun n => (hi n).symm)⟩

theorem Crossing.limiting_point (P : Crossing δ) (hp : P.reflects α ω)
    (M : ∀ n, Sheets (r n) (q n) L) {U : Ultrafilter ℕ}
    (hr : Tendsto r (U : Filter ℕ) (𝓝 α))
    (hq : ∀ n, 0 < q n) (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n))
    (hδ : δ ≤ 1/8) (i : ∀ n, Labels (r n) (q n))
    (z : ℕ → ℝ) (hz : ∀ n, z n ∈ P.J)
    (hz' : ∀ n, P.e (z n) = (M n).graph (i n) (P.k (z n))) :
    ∃ x ∈ energies ω, Tendsto z (U : Filter ℕ) (𝓝 x) := by
  obtain ⟨x,hx,ht⟩ := P.compact.ultrafilter_le_nhds' (U.map z)
    (Ultrafilter.mem_map.mpr (Eventually.of_forall hz))
  rw [Ultrafilter.coe_map] at ht
  change Tendsto z (U : Filter ℕ) (𝓝 x) at ht
  have hw := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hz⟩
  refine ⟨x,hp x hx (spectrum_limit hr ((P.lipE.continuousOn x hx).tendsto.comp hw)
    ((P.lipK.continuousOn x hx).tendsto.comp hw) hq hη ?_),ht⟩
  intro n
  simp only [Function.comp_apply,hz']
  exact ((M n).branch (i n)).graph.mem _ (P.maps hδ (hz n))

/-- The very same ultrafilter is used for every starting energy. The
maximal solution used to witness spectral membership may depend on it. -/
theorem Crossing.lift (P : Crossing δ) (hp : P.reflects α ω)
    (hα : Irrational α) (hr : Tendsto r atTop (𝓝 α))
    (hq : ∀ n, 0 < q n) (hη : ∀ n, IsPrimitiveRoot (root (r n)) (q n))
    (hs : ∀ n, SlopeControl (r n) (q n) C)
    (hδ : δ ≤ 1/8) (hc : 0 ≤ C) (he : C * δ ≤ ε) :
    ∃ (A : ℝ) (f : energies α → ℝ), 0 ≤ A ∧ (∀ x, f x ∈ energies ω) ∧
      ∀ x y : energies α, |(x:ℝ) - (y:ℝ)| ≤ 32 * (A * |f x - f y|) ^ Real.exp (-ε) := by
  classical
  obtain ⟨L,hL⟩ := sheets
  let M := fun n => Classical.choice (hL (hq n) (hη n))
  choose i hi using fun x : energies α => follow M hα hr hq hη x.property
  choose z hz hz' using fun (x : energies α) n => P.intersects hδ
    (hq n) (hη n) (M n) (i x n)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  choose f hf ht using fun x => P.limiting_point hp M (U := U) (hr.mono_left hU) hq hη
    hδ (i x) (z x) (hz x) (hz' x)
  refine ⟨P.scale L,f,P.scale_nonneg,hf,?_⟩
  intro x y
  have hl := ((hi x).sub (hi y)).abs.mono_left hU
  have hu := ((((ht x).sub (ht y)).abs.const_mul (P.scale L)).rpow_const
    (Or.inr (Real.exp_pos (-ε)).le)).const_mul 32
  exact le_of_tendsto_of_tendsto hl hu (Eventually.of_forall fun n =>
    P.pair hδ (hq n) (hη n) (hs n) hc he (M n) (i x n) (i y n)
      (hz x n) (hz y n) (hz' x n) (hz' y n))

end CriticalAMO.Distortion
