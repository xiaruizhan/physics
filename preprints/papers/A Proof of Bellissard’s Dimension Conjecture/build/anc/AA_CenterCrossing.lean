module

public import AA_CenterDistortion

/-! # Quantitative intersection with an unoriented crossing arc -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Set Chambers RotationJet
open scoped NNReal

/-- The source parameter is the original energy. The two Lipschitz constants
are allowed to depend arbitrarily on the prefix producing the arc. -/
structure Crossing (δ : ℝ) where
  J : Set ℝ
  compact : IsCompact J
  connected : IsPreconnected J
  e : ℝ → ℝ
  k : ℝ → ℝ
  A : ℝ≥0
  B : ℝ≥0
  lipE : LipschitzOnWith A e J
  lipK : LipschitzOnWith B k J
  low : ∃ t ∈ J, e t ≤ -8
  high : ∃ t ∈ J, 8 ≤ e t
  small : ∀ t ∈ J, |k t| ≤ δ

variable {δ r C ε : ℝ} {L : ℝ≥0} {q : ℕ} (P : Crossing δ)

theorem Crossing.maps (hδ : δ ≤ 1/8) : MapsTo P.k P.J strip :=
  fun t ht => mem_strip.mpr ((P.small t ht).trans hδ)

theorem Crossing.intersects (hδ : δ ≤ 1/8) (hq : 0 < q)
    (hη : IsPrimitiveRoot (root r) q) (M : Sheets r q L) (i : Labels r q) :
    ∃ t ∈ P.J, P.e t = M.graph i (P.k t) := by
  obtain ⟨a,ha,ha'⟩ := P.low
  obtain ⟨b,hb,hb'⟩ := P.high
  have h := P.maps hδ
  exact P.connected.intermediate_value₂ ha hb P.lipE.continuousOn
    ((M.branch i).graph.cont.comp P.lipK.continuousOn h)
    (ha'.trans (abs_le.mp (bounded M i hq hη (h ha))).1)
    ((abs_le.mp (bounded M i hq hη (h hb))).2.trans hb')

def Crossing.scale (L : ℝ≥0) : ℝ := P.A + (L:ℝ)*P.B

theorem Crossing.scale_nonneg : 0 ≤ P.scale L := by unfold scale; positivity

theorem Crossing.pair (hδ : δ ≤ 1/8) (hq : 0 < q)
    (hη : IsPrimitiveRoot (root r) q) (hs : SlopeControl r q C)
    (hc : 0 ≤ C) (he : C * δ ≤ ε) (M : Sheets r q L)
    (i j : Labels r q) {u v : ℝ} (hu : u ∈ P.J) (hv : v ∈ P.J)
    (hu' : P.e u = M.graph i (P.k u)) (hv' : P.e v = M.graph j (P.k v)) :
    |M.graph i 0 - M.graph j 0| ≤
      32 * (P.scale L * |u-v|) ^ Real.exp (-ε) := by
  have h := P.maps hδ
  refine (transport M i j hq hη hs (h hu)
    ((mul_le_mul_of_nonneg_left (P.small u hu) hc).trans he)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ?_ (by positivity))
    (by norm_num)
  rw [← hu',← Real.dist_eq,← Real.dist_eq,scale,add_mul,mul_assoc]
  refine (dist_triangle _ (P.e v) _).trans (add_le_add (P.lipE.dist_le_mul _ hu _ hv) ?_)
  rw [hv',dist_comm]
  exact ((M.branch j).trace.lip.dist_le_mul _ (h hu) _ (h hv)).trans
    (mul_le_mul_of_nonneg_left (P.lipK.dist_le_mul _ hu _ hv) L.coe_nonneg)

end CriticalAMO.Distortion
