module

public import AA_ExteriorBranch

/-! # The compact exterior estimate from fixed local windows -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors HalfShift.Chart Filter Set
open AntiDecay (RealParams complexify)
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise

variable {h η : ℝ} {p : Point}

/-- Fixed complex parameter neighborhood and exponent, common to all
sufficiently small admissible frequencies. The coefficients may vary. -/
def Source (p : Point) : Prop :=
  ∃ S : Set Params, S ∈ 𝓝 p.params ∧ ∃ B K : ℝ, 0 < B ∧
    ∀ h : ℝ, 0 < h → h < B → Gauss.SmallDivisor h →
      ∃ A P Q : Params → Mat, Bound h K S (height P Q) ∧
        ∀ v : Point, v.params ∈ S → ∃ q, Output h v A P Q q

def Below (v : RealParams) (B : ℝ) : Prop :=
  ∀ p : Point, (p.e,p.s,p.k) = v → ∀ h : ℝ, 0 < h → h < B →
    Gauss.SmallDivisor h → Local h p

theorem Source.near (a : Source p) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ v in 𝓝 (p.e,p.s,p.k), Below v B := by
  obtain ⟨S,hs,B,K,hB,hw⟩ := a
  have hc : Continuous complexify := by unfold complexify; fun_prop
  refine ⟨B,hB,?_⟩
  have hn : ∀ᶠ v in 𝓝 p.params, S ∈ 𝓝 v := eventually_mem_nhds_iff.mpr hs
  filter_upwards [(hc.tendsto (p.e,p.s,p.k)).eventually hn] with v hv
  rintro q rfl h hh hb hd
  obtain ⟨A,P,Q,ha,ho⟩ := hw h hh hb hd
  exact ⟨S,hv,K,A,P,Q,ha,ho⟩

theorem Below.mono {v : RealParams} {a b : ℝ} (ha : Below v a) (hb : b ≤ a) :
    Below v b := fun p hp h hh hs => ha p hp h hh (hs.trans_le hb)

theorem compact_below {K : Set RealParams} (hK : IsCompact K)
    (hl : ∀ v ∈ K, ∃ B : ℝ, 0 < B ∧ ∀ᶠ w in 𝓝 v, Below w B) :
    ∃ B : ℝ, 0 < B ∧ ∀ v ∈ K, Below v B := by
  apply hK.induction_on (p := fun S => ∃ B : ℝ, 0 < B ∧ ∀ v ∈ S, Below v B)
  · exact ⟨1,one_pos,by simp⟩
  · rintro S T hs ⟨b,hb,ht⟩
    exact ⟨b,hb,fun v hv => ht v (hs hv)⟩
  · rintro S T ⟨a,ha,hs⟩ ⟨b,hb,ht⟩
    refine ⟨min a b,lt_min ha hb,fun v hv => ?_⟩
    rcases hv with h|h
    · exact (hs v h).mono (min_le_left _ _)
    · exact (ht v h).mono (min_le_right _ _)
  · intro v hv
    obtain ⟨b,hb,hn⟩ := hl v hv
    exact ⟨{w | Below w b},mem_nhdsWithin_of_mem_nhds hn,b,hb,fun _ hw => hw⟩

theorem uniform_local {a b : ℝ}
    (hw : ∀ p : Point, a ≤ p.e → p.e ≤ b → |p.k| ≤ 1 → Source p) :
    ∃ B : ℝ, 0 < B ∧ ∀ h : ℝ, 0 < h → h < B → Gauss.SmallDivisor h →
      ∀ p : Point, a ≤ p.e → p.e ≤ b → |p.k| ≤ 1 → Local h p := by
  let K : Set RealParams := (Icc a b ×ˢ Metric.sphere (0:ℂ) 1 ×ˢ Icc (-1) 1) ∩
    {v | RealUpper.Surface v.1 v.2.1 v.2.2}
  have hK : IsCompact K :=
    (isCompact_Icc.prod ((isCompact_sphere _ _).prod isCompact_Icc)).inter_right
      AntiDecay.surface_closed
  have hm (v : RealParams) : v ∈ K ↔
      ((a ≤ v.1 ∧ v.1 ≤ b) ∧ ‖v.2.1‖ = 1 ∧ |v.2.2| ≤ 1) ∧
        RealUpper.Surface v.1 v.2.1 v.2.2 := by
    simp [K,abs_le]
  obtain ⟨B,hB,hl⟩ := compact_below hK (fun v hv => by
    obtain ⟨⟨⟨he,he'⟩,hs,hk⟩,hp⟩ := (hm v).mp hv
    exact (hw ⟨v.1,v.2.1,v.2.2,hs,hp⟩ he he' hk).near)
  refine ⟨B,hB,fun h hh hb hd p he he' hk => ?_⟩
  exact hl (p.e,p.s,p.k) ((hm _).mpr ⟨⟨⟨he,he'⟩,p.phase_unit,hk⟩,p.surface⟩)
    p rfl h hh hb hd

/-- All windows for the entire band can be fixed before choosing h. -/
theorem a6 (hη : 0 < η)
    (hw : ∀ p : Point, 4 + η ≤ p.e → p.e ≤ 5 → |p.k| ≤ 1 → Source p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      ∀ p : Point, 4 + η ≤ p.e → p.e ≤ 5 → |p.k| ≤ 1 → (p.k = 0 → p.s = -1) →
      ∃ q : Point, Occurs h p q ∧ q.k^2 ≤ Real.exp (-(1/(4*h))) := by
  obtain ⟨B,hB,hl⟩ := uniform_local hw
  obtain ⟨δ,hδ,ha⟩ := from_windows hη
  exact ⟨min B δ,lt_min hB hδ,fun h hh hs hd =>
    ha h hh (lt_min_iff.mp hs).2 hd (hl h hh (lt_min_iff.mp hs).1 hd)⟩

theorem a6_height (hη : 0 < η)
    (hw : ∀ p : Point, 4 + η ≤ p.e → p.e ≤ 5 → |p.k| ≤ 1 → Source p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      ∀ p : Point, 4 + η ≤ p.e → p.e ≤ 5 → |p.k| ≤ 1 → (p.k = 0 → p.s = -1) →
      ∀ (A P Q : Params → Mat) (q : Point), Output h p A P Q q →
      ‖height P Q p.params‖ ≤ Real.exp (-(1/(4*h))) := by
  obtain ⟨δ,hδ,ha⟩ := a6 hη hw
  refine ⟨δ,hδ,fun h hh hs hd p he he' hk hn A P Q q ho => ?_⟩
  obtain ⟨v,hv,hu⟩ := ha h hh hs hd p he he' hk hn
  rw [ho.2.2.2.1,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    graph_sq (q := q) hh hd (ho.2.2.1 hn) hv.2]
  exact hu

end CriticalAMO.Monodromy.Exterior
