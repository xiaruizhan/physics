module

public import AA_ExteriorSlit

/-! # Compactness gives the full real band estimate (A7) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors Filter Set
open AntiDecay (RealParams)
open scoped Topology Matrix.Norms.Elementwise

def Flat (h : ℝ) (p : Point) : Prop :=
  ∃ q : Point, Step h p.matrix q.matrix ∧
    ((p.k = 0 → p.s = -1) → ChartGraph h (coord p) (.inl (coord q))) ∧
    q.k^2 ≤ Real.exp (-(1/(8*h)))

theorem RealControl.flat {p : Point} (hc : RealControl p) :
    ∃ U ∈ 𝓝 (realData p), ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → h < B →
      Gauss.SmallDivisor h → ∀ v : Point, realData v ∈ U → Flat h v := by
  obtain ⟨_,U,-,hu,B,_,hb,hf⟩ := hc
  refine ⟨U,hu,B,hb,fun h hh hs hd v hv => ?_⟩
  obtain ⟨_,_,_,-,ho,he⟩ := hf h hh hs hd
  obtain ⟨hm,hl⟩ := he v hv
  obtain ⟨q,hq,-,hg,hg',-⟩ := ho v hm
  rw [hg',Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hl
  exact ⟨q,hq,hg,hl⟩

def Band (x : ℝ × ℝ) (y : ℂ × ℝ) : Prop :=
  ∀ p : Point, realData p = (x.1,y) → 0 < x.2 → Gauss.SmallDivisor x.2 → Flat x.2 p

theorem band_near (hw : ∀ v : Point, 4 ≤ v.e → v.e ≤ 5 → |v.k| ≤ 1 → Source v) :
    ∀ᶠ x in 𝓝 ((4:ℝ),(0:ℝ)), ∀ y ∈ Metric.sphere (0:ℂ) 1 ×ˢ Icc (-1:ℝ) 1, Band x y := by
  have hC : Continuous (fun z : (ℝ × ℝ) × ℂ × ℝ => (z.1.1,z.2)) := by fun_prop
  apply ((isCompact_sphere _ _).prod isCompact_Icc).eventually_forall_of_forall_eventually
  intro y hy
  by_cases he : RealUpper.Surface 4 y.1 y.2
  · have hs : ‖y.1‖ = 1 := by simpa using hy.1
    have hk : |y.2| ≤ 1 := abs_le.mpr hy.2
    let p : Point := ⟨4,y.1,y.2,hs,he⟩
    have ho : Outside := fun v hv => hw v hv.le
    obtain ⟨U,hu,B,hB,hf⟩ := (real_control ho (hw p le_rfl (by norm_num [p]) hk) rfl hk).flat
    have ht : Continuous (fun z : (ℝ × ℝ) × ℂ × ℝ => z.1.2) := by fun_prop
    filter_upwards [(hC.tendsto ((4,0),y)).eventually
      (show ∀ᶠ v in 𝓝 (realData p), v ∈ U from hu),
      (ht.tendsto ((4,0),y)).eventually (gt_mem_nhds hB)] with z hz hz'
    intro v hv hh hd
    exact hf _ hh hz' hd v (hv.symm ▸ hz)
  have hn := AntiDecay.surface_closed.isOpen_compl.mem_nhds
    (show ((4:ℝ),y) ∈ {v : RealParams | RealUpper.Surface v.1 v.2.1 v.2.2}ᶜ from he)
  filter_upwards [hC.continuousAt.preimage_mem_nhds hn] with z hz
  intro v hv hh hd
  exact (hz (show (z.1.1,z.2) ∈ {v : RealParams | RealUpper.Surface v.1 v.2.1 v.2.2} by
    rw [← hv]; exact v.surface)).elim

theorem a7 (hw : ∀ v : Point, 4 ≤ v.e → v.e ≤ 5 → |v.k| ≤ 1 → Source v) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      ∀ p : Point, |p.e-4| ≤ δ → |p.k| ≤ 1 → Flat h p := by
  obtain ⟨ε,hε,hg⟩ := Metric.eventually_nhds_iff.mp (band_near hw)
  refine ⟨min (ε/2) 1,by positivity,min_le_right _ _,fun h hh hs hd p he hk => ?_⟩
  have hx : dist (p.e,h) ((4:ℝ),(0:ℝ)) < ε := by
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hh,max_lt_iff]
    constructor <;> linarith [min_le_left (ε/2) 1]
  exact hg hx (p.s,p.k) ⟨by simp [p.phase_unit],abs_le.mp hk⟩ p rfl hh hd

end CriticalAMO.Monodromy.Exterior
