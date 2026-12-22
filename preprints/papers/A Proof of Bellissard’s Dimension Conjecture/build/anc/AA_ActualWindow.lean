module

public import AA_WindowMatrix
public import AA_ExteriorBand

/-! # Real edge flattening with no assumed input frames or weak equations -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open HalfShift HalfShift.Chart AntiDecay Galerkin.Companion WindowAnchors Set Filter
open Tangent (Mat)
open Complex (I)
open scoped Matrix.Norms.Elementwise Topology

variable {h δ C M : ℝ} {l : ℂ} {S : Set Params}

theorem actual (hS : IsOpen S) (hh : 0 < h) (hs : h < 1/8)
    (hd : Gauss.SmallDivisor h) (hδ : 0 < δ) (hC : 0 ≤ C)
    (hw : ∀ w ∈ S, good h δ l w) (hm : ∀ w ∈ S, ‖w‖ ≤ M)
    (hc : ∀ w ∈ S, costed h C l w) :
    let K := budget (C * rowCap δ M) M
    ∃ A P Q : Params → Mat, Bound h K S A ∧ Bound h K S P ∧ Bound h K S Q ∧
      Bound h K S (height P Q) ∧ ∀ v : Point, v.params ∈ S → ∃ q, Output h v A P Q q := by
  let J := {v : Point // v.params ∈ S}
  let p : J → Point := Subtype.val
  have hp (i : J) : (p i).params ∈ S := i.property
  let c := fun i : J => Classical.choice (construct (p i).phase_unit (p i).surface hh hd)
  choose W ho hr using fun i : J => chart_rows (l := l) (c i) hh hs (p i).surface
    (hw _ (hp i))
  have hm' (w : Params) (hw : w ∈ S) : ‖w.1‖ ≤ M :=
    (norm_fst_le _).trans (hm w hw)
  have ha := anchors hS hh hs hδ hw hm' hC hc hp ho hr
  obtain ⟨A,P,Q,hA,hP,hQ,hb,hu⟩ := ha.r8 ho hh (by linarith) hm
  exact ⟨A,P,Q,hA,hP,hQ,hb,fun v hv => hu ⟨v,hv⟩⟩

theorem source (p : Point) (he : -4 < p.e) (hk : |p.k| ≤ 1) : Source p := by
  let l := I*HalfShift.Chart.slope p.k
  obtain ⟨ha,hb,hu⟩ := slope_avoids he hk p.phase_unit (surface_im p.phase_unit p.surface)
  obtain ⟨δ,H,C,hδ,hH,hs,hC,hn⟩ := sample_neighborhood (l := l) (v := p.params)
    (by simpa [Point.params,complexify] using he) ha hb hu
  let M := ‖p.params‖+1
  have hn' : ∀ᶠ v in 𝓝 p.params, ‖v‖ < M :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨S,hsub,hS,hp⟩ := mem_nhds_iff.mp (hn.and hn')
  refine ⟨S,hS.mem_nhds hp,H,budget (C * rowCap δ M) M,hH,?_⟩
  intro h hh hsmall hd
  obtain ⟨A,P,Q,-,-,-,hb',ho⟩ := actual (h := h) (l := l) hS hh (hsmall.trans hs) hd hδ hC.le
    (fun _ hv => ((hsub hv).1 h hh hsmall.le).1) (fun _ hv => (hsub hv).2.le)
    (fun _ hv => ((hsub hv).1 h hh hsmall.le).2)
  exact ⟨A,P,Q,hb',ho⟩

theorem edge_flat :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      ∀ p : Point, |p.e-4| ≤ δ → |p.k| ≤ 1 → Flat h p :=
  a7 (fun v hv _ hk => source v (by linarith) hk)

end CriticalAMO.Monodromy.Exterior
