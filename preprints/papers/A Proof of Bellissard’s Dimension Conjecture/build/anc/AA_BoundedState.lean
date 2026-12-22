module

public import AA_Peak
public import AA_Measurable

/-! # Phase union spectrum: normalized bounded states and a closed graph -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Harper
open Filter Topology Set

abbrev States := ℝ × (ℤ → ℂ)

def box : Set States :=
  Icc 0 1 ×ˢ {u | ∀ i : ℤ, ‖u i‖ ≤ 2}

theorem compact_box : IsCompact box := by
  refine isCompact_Icc.prod (isCompact_pi_infinite (s := fun _ : ℤ => {z : ℂ | ‖z‖ ≤ 2}) fun i => ?_)
  simpa [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) 2

def defect (α E : ℝ) (p : States) (i : ℤ) : ℂ :=
  (E : ℂ) * p.2 i - (p.2 (i+1) + p.2 (i-1) + V α p.1 i * p.2 i)

theorem approx_box {α E θ : ℝ} (h : E ∈ spectrum ℝ (phaseH α θ)) (N : ℕ) :
    ∃ p ∈ box, p.2 0 = 1 ∧ ∀ i ∈ win N, ‖defect α E p i‖ ≤ 2 / ((N:ℝ)+1) := by
  obtain ⟨u,j,hj,hs⟩ := localized h (N+1) (N+1)
  let φ := Int.fract (θ + j*α)
  let v (i : ℤ) := if i ∈ win (N+1) then u (j+i) / u j else 0
  have hp := norm_pos_iff.mpr hj
  have hv (i : ℤ) (hi : i ∈ win (N+1)) : v i = u (j+i) / u j := ite_eq_left hi
  refine ⟨(φ,v), ⟨⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩, ?_,?_⟩
  · intro i
    change ‖v i‖ ≤ 2
    by_cases hi : i ∈ win (N+1)
    · rw [hv _ hi, norm_div, div_le_iff₀ hp]
      exact (hs i hi).1
    · simp [v,hi]
  · change v 0 = 1
    rw [hv _ (mem_win.mpr (by omega)), add_zero, div_self hj]
  intro i hi
  rw [mem_win] at hi
  have hi' : i ∈ win (N+1) := mem_win.mpr (by omega)
  have he : defect α E (φ,v) i = (E • u - phaseH α θ u : Space) (j+i) / u j := by
    change (E : ℂ) * v i - (v (i+1) + v (i-1) + V α (Int.fract (θ + j*α)) i * v i) =
      ((E : ℂ) * u (j+i) - phaseH α θ u (j+i)) / u j
    rw [V_shift, hv _ hi', hv _ (mem_win.mpr (by omega)), hv _ (mem_win.mpr (by omega)),
      phaseH_apply, V, add_assoc j i, add_sub_assoc j i]
    ring
  rw [he, norm_div, div_le_div_iff₀ hp (by positivity), mul_comm _ ((N:ℝ)+1)]
  exact (hs i hi').2

def PhaseSpectrum (α E : ℝ) : Prop := ∃ θ, E ∈ spectrum ℝ (phaseH α θ)

theorem limit_state {α E : ℕ → ℝ} {a b : ℝ}
    (hα : Tendsto α atTop (𝓝 a)) (hE : Tendsto E atTop (𝓝 b))
    (hs : ∀ n, PhaseSpectrum (α n) (E n)) :
    ∃ p ∈ box, p.2 0 = 1 ∧ Solves a p.1 b p.2 := by
  choose θ hθ using hs
  choose p hp hnorm herr using fun n => approx_box (hθ n) n
  obtain ⟨q,hq,φ,hφ,ht⟩ := compact_box.tendsto_subseq hp
  have hx (i : ℤ) : Tendsto (fun n => (p (φ n)).2 i) atTop (𝓝 (q.2 i)) :=
    tendsto_pi_nhds.mp ht.snd_nhds i
  refine ⟨q,hq,?_,?_⟩
  · have hz := hx 0
    simp_rw [hnorm] at hz
    exact tendsto_nhds_unique hz tendsto_const_nhds
  intro i
  have hcont : Continuous (fun z : (ℝ × ℝ) × States => defect z.1.1 z.1.2 z.2 i) := by
    unfold defect V
    fun_prop
  have hw := (hα.prodMk_nhds hE).comp hφ.tendsto_atTop
  have hh : Tendsto (fun n => defect (α (φ n)) (E (φ n)) (p (φ n)) i) atTop
      (𝓝 (defect a b q i)) := hcont.continuousAt.tendsto.comp (hw.prodMk_nhds ht)
  have hg : Tendsto (fun n => (2:ℝ) / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun n => (φ n : ℝ))
      (fun n => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop))
  have hzero : ‖defect a b q i‖ ≤ 0 := by
    apply le_of_tendsto_of_tendsto hh.norm hg
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop i.natAbs)] with n hn
    exact herr _ i (mem_win.mpr (by omega))
  exact (sub_eq_zero.mp (show defect a b q i = 0 by simpa using hzero)).symm

theorem phaseSpectrum_iff (α E : ℝ) :
    PhaseSpectrum α E ↔ ∃ p ∈ box, p.2 0 = 1 ∧ Solves α p.1 E p.2 := by
  constructor
  · exact fun h => limit_state tendsto_const_nhds tendsto_const_nhds (fun _ => h)
  · rintro ⟨p,hp,h0,hs⟩
    exact ⟨p.1,mem_of_bounded hs hp.2 (h0 ▸ one_ne_zero : p.2 0 ≠ 0)⟩

theorem closed_phaseSpectrum : IsClosed {p : ℝ × ℝ | PhaseSpectrum p.1 p.2} := by
  refine IsSeqClosed.isClosed fun u p hu ht => ?_
  exact (phaseSpectrum_iff _ _).mpr (limit_state ht.fst_nhds ht.snd_nhds hu)

theorem energies_iff {α : ℝ} (hα : Irrational α) (E : ℝ) :
    E ∈ energies α ↔ ∃ p ∈ box, p.2 0 = 1 ∧ Solves α p.1 E p.2 := by
  rw [← phaseSpectrum_iff, PhaseSpectrum]
  simp [spectrum_phaseH ℝ hα, energies]

end CriticalAMO.Harper
