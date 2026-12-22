module

public import AA_W4Seam
public import AA_W10Chart
public import AA_W10Integral
public import AA_WindingEdge
import Mathlib.Tactic.Linarith

/-! # Uniform control near the zero-frequency slice on a compact input band -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RealWinding

def frozenBand (d : ℝ) : Set P :=
  (Icc (0:ℝ) (1/2) ×ˢ Icc (-(1/2):ℝ) (1/2)) ∩
    angle ⁻¹' Icc (arctan (bandLow d)) (arctan (bandHigh d))

variable {d h ε : ℝ} {p : P}

theorem frozen_compact (d : ℝ) : IsCompact (frozenBand d) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_Icc.preimage continuous_angle)

theorem frozen_cell (hp : p ∈ frozenBand d) : p ∈ cell := by
  obtain ⟨⟨hx,hy⟩,h⟩ := hp
  have hx' : p.1 ≤ 1/2 := hx.2
  refine ⟨⟨hx.1,by linarith⟩,abs_le.mpr hy,fun hz => ⟨hx.1.lt_of_ne ?_,by linarith⟩⟩
  intro he
  have hh : angle p < π/2 := h.2.trans_lt (arctan_lt_pi_div_two _)
  simp [angle,cap,hz,← he] at hh

theorem frozen_of_energy (hp : p ∈ cell) (hx : p.1 ≤ 1/2)
    (he : energy p ∈ Icc (bandLow d) (bandHigh d)) : p ∈ frozenBand d := by
  refine ⟨⟨⟨hp.1.1,hx⟩,abs_le.mp hp.2.1⟩,?_⟩
  have ha : arctan (energy p) = angle p := arctan_tan (angle_range hp).1 (angle_range hp).2
  change angle p ∈ Icc (arctan (bandLow d)) (arctan (bandHigh d))
  rw [← ha]
  exact ⟨arctan_mono he.1,arctan_mono he.2⟩

theorem local_cont (d : ℝ) : ContinuousOn (fun z : ℝ × P => cellLabel z.1 z.2)
    (Icc (0:ℝ) (1/2) ×ˢ frozenBand d) := by
  refine cellLabel_interior.mono (fun z hz => ?_)
  exact ⟨⟨hz.1.1,hz.1.2.trans_lt (by norm_num)⟩,frozen_cell hz.2⟩

theorem uniform_frozen (d : ℝ) (he : 0 < ε) : ∃ H : ℝ, 0 < H ∧
    ∀ h : ℝ, 0 < h → h < H → ∀ p ∈ frozenBand d, |cellLabel h p - cellLabel 0 p| < ε := by
  have hu := (isCompact_Icc.prod (frozen_compact d)).uniformContinuousOn_of_continuous
    (local_cont d)
  obtain ⟨R,hR,hg⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨min R (1/2),by positivity,fun h hh hs p hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  have ht : dist (h,p) ((0:ℝ),p) < R := by
    simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos hh,hh.le] using h₁
  rw [← Real.dist_eq]
  exact hg (h,p) ⟨⟨hh.le,h₂.le⟩,hp⟩ (0,p) ⟨⟨le_rfl,by norm_num⟩,hp⟩ ht

theorem frozen_label (hp : p ∈ cell) (he : energy p ∈ Ioo (2:ℝ) 4) :
    cellLabel 0 p = Frozen.profile (energy p) := by
  rw [cellLabel_eq _ hp,Chart.label]
  let v := point 0 p hp
  have hv : v.e = energy p := physical_zero p
  have hs : 0 < v.s.re := phase_pos hp ⟨by linarith [he.1],he.2⟩
  have hx (x : ℝ) : 0 < (lin (Chart.matrix v x)).re := by
    rw [chart_re,hv]
    linarith [he.1,cos_le_one (2*π*x)]
  exact Frozen.profile_eq (Chart.loop v) (chart_det v)
    (fun x => by rw [Chart.loop_A,chart_re,hv,Frozen.tau])
    hx (fun x => chart_im x hs) (fun x => Chart.angle_pos v x hs (hx x))

/-- A genuine plane label: on the signed finite chart it agrees with
the physical loop, and the vertical integer offsets are additive. -/
def PhysicalLabel (L : P → ℝ) (h : ℝ) : Prop :=
  Shift L h ∧ ∀ p ∈ cell, L p = cellLabel h p

variable {C : ℝ} {L : P → ℝ}

theorem band_range (hd : d ∈ Ioc (0:ℝ) 1) :
    2 < bandLow d ∧ bandLow d < bandHigh d ∧ bandHigh d < 4 := by
  unfold bandLow bandHigh
  exact ⟨by linarith [hd.2],by linarith [hd.1],by linarith [hd.1]⟩

theorem PhysicalLabel.approx (hl : PhysicalLabel L h) (hd : d ∈ Ioc (0:ℝ) 1) (hh : 0 < h)
    (hs : h*(heightBound C+1) ≤ ε/2)
    (hg : ∀ q ∈ frozenBand d, |cellLabel h q-cellLabel 0 q| < ε/2)
    (hp : p ∈ band C d) : |L p - Frozen.profile (energy p)| ≤ ε := by
  obtain ⟨q,j,hq,he,hE⟩ := in_cell_of_band hd hp
  have hv : q.1 = p.1 := (congrArg Prod.fst he).symm
  have hv' : (j:ℝ) = p.2 - q.2 := by
    have hh' : p.2 = q.2 + j := congrArg Prod.snd he
    linarith
  have hj : |(j:ℝ)| ≤ heightBound C + 1 := by
    rw [hv']
    exact (abs_sub _ _).trans (add_le_add hp.2.1 (hq.2.1.trans (by norm_num)))
  have hb : q ∈ frozenBand d := frozen_of_energy hq (by rw [hv]; exact hp.1.2)
    (by rw [hE]; exact hp.2.2)
  obtain ⟨h₁,-,h₂⟩ := band_range hd
  have hq' : energy q ∈ Ioo (2:ℝ) 4 := by
    rw [hE]
    exact ⟨h₁.trans_le hp.2.2.1,hp.2.2.2.trans_lt h₂⟩
  have ht : L p = cellLabel h q + h*j := by
    have hw := hl.1 q (0,j)
    rw [show p = q + embed (0,j) by rw [he]; ext <;> simp [embed],hw,hl.2 q hq]
    simp [weight]
  rw [ht,← hE,← frozen_label hq hq',add_sub_right_comm]
  have hu : |h*j| ≤ ε/2 := by
    rw [abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left hj hh.le).trans hs
  exact (abs_add_le _ _).trans ((add_le_add (hg q hb).le hu).trans (by linarith))

theorem w10_of_label (hd : d ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∃ H : ℝ, 0 < H ∧ ∀ {h : ℝ} {L : P → ℝ},
      0 < h → h < H → PhysicalLabel L h → W10 L C d c := by
  obtain ⟨hl,hm,hu⟩ := band_range hd
  have hk := Frozen.profile_strict (by linarith : 0 ≤ bandLow d) hm hu.le
  let c := (Frozen.profile (bandLow d) - Frozen.profile (bandHigh d))/3
  have hc : 0 < c := by unfold c; linarith
  have hb : 0 < heightBound C+1 := by unfold heightBound allowance; positivity
  obtain ⟨R,hR,hg⟩ := uniform_frozen d (show 0 < c/2 by positivity)
  refine ⟨c,hc,min R (c/2/(heightBound C+1)),by positivity,?_⟩
  intro h L hh hs hL p hp q hq he he'
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  have h₀ := ((lt_div_iff₀ hb).mp hs₂).le
  have hp' := hL.approx hd hh h₀ (hg h hh hs₁) hp
  have hq' := hL.approx hd hh h₀ (hg h hh hs₁) hq
  rw [he] at hp'
  rw [he'] at hq'
  unfold c at *
  linarith [(abs_le.mp hp').2,(abs_le.mp hq').1]

end CriticalAMO.Winding
