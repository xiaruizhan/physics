module

public import AA_CenterMotion
public import AA_LogSeparation

/-! # Inverse distortion of the ordered center motion on a whole strip -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Distortion
open Chambers RotationJet Set Filter
open scoped Topology NNReal

variable {r t C ε : ℝ} {q : ℕ} {L : ℝ≥0}

def SlopeControl (r : ℝ) (q : ℕ) (C : ℝ) : Prop :=
  ∀ (g f : ℝ → ℝ) (t : ℝ), |t| ≤ 1/8 →
    DifferentiableAt ℝ g t → (∀ᶠ k in 𝓝 t, (k,g k) ∈ locus (Energy.chart 1) r q) →
    DifferentiableAt ℝ f t → (∀ᶠ k in 𝓝 t, (k,f k) ∈ locus (Energy.chart 1) r q) →
    g t ≠ f t → |deriv g t - deriv f t| ≤ C * |g t - f t| * Real.log (32 / |g t - f t|)

abbrev strip := uIcc (-(1/8:ℝ)) (1/8)
abbrev Labels (r : ℝ) (q : ℕ) := ↥(fiber (Energy.chart 1) r q (-(1/8)))
abbrev Sheets (r : ℝ) (q : ℕ) (L : ℝ≥0) := Motion (Energy.chart 1) r q L (-(1/8)) (1/8)

theorem mem_strip : t ∈ strip ↔ |t| ≤ 1/8 := by
  rw [strip,uIcc_of_le (by norm_num),mem_Icc,abs_le]

theorem mid : (0:ℝ) ∈ strip := mem_strip.mpr (by norm_num)

theorem sheets : ∃ L : ℝ≥0, ∀ {r : ℝ} {q : ℕ}, 0 < q →
    IsPrimitiveRoot (root r) q → Nonempty (Sheets r q L) := by
  obtain ⟨L,hL⟩ := energy_motion (ε := 1) (by norm_num)
  exact ⟨L,fun hq hη => hL hq hη fun _ ht => mem_strip.mp ht⟩

variable (M : Sheets r q L) (x y : Labels r q)

theorem label {e : ℝ} (he : center (root r) q e 1 0 = 0) :
    ∃ i : Labels r q, M.graph i 0 = e := by
  have hm : e ∈ fiber (Energy.chart 1) r q 0 := by
    rw [harper_fiber (by norm_num : (1:ℝ)^2 = 1)]
    simpa using he
  obtain ⟨i,hi⟩ := (M.transport 0 mid).surjective ⟨e,hm⟩
  exact ⟨i,(M.eval 0 mid i).symm.trans (congrArg Subtype.val hi)⟩

theorem separated (h : x ≠ y) (ht : t ∈ strip) : M.graph x t ≠ M.graph y t := by
  rw [← M.eval t ht, ← M.eval t ht]
  exact fun he => h ((M.transport t ht).injective (Subtype.ext he))

theorem bounded (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q) (ht : t ∈ strip) :
    |M.graph x t| ≤ 8 := by
  have hv := (M.branch x).graph.mem t ht
  simpa [Energy.chart] using (center_energy_lt_eight hq hη ((mem_strip.mp ht).trans (by norm_num)) hv.1.2 hv.2).le

theorem transport (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hs : SlopeControl r q C) (ht : t ∈ strip) (he : C * |t| ≤ ε) :
    |M.graph x 0 - M.graph y 0| ≤
      32 * |M.graph x t - M.graph y t| ^ Real.exp (-ε) := by
  by_cases hxy : x = y
  · subst y
    rw [sub_self,abs_zero]
    positivity
  have hi : uIcc 0 t ⊆ strip := uIcc_subset_uIcc mid ht
  refine inverse (f := fun k => M.graph x k - M.graph y k) (C := C)
    (((M.branch x).graph.cont.mono hi).sub ((M.branch y).graph.cont.mono hi)) ?_ ?_
    (by simpa using he)
  · intro k hk
    refine ⟨sub_ne_zero.mpr (separated M x y hxy (hi hk)),?_⟩
    exact (abs_sub _ _).trans ((add_le_add (bounded M x hq hη (hi hk))
      (bounded M y hq hη (hi hk))).trans (by norm_num))
  intro k hk
  have h₁ : k ∈ uIoo (-(1/8:ℝ)) (1/8) :=
    ⟨lt_of_le_of_lt (hi (left_mem_Icc.mpr min_le_max)).1 hk.1,
      lt_of_lt_of_le hk.2 (hi (right_mem_Icc.mpr min_le_max)).2⟩
  have h₂ := hi (uIoo_subset_uIcc_self hk)
  have hd (i : Labels r q) := ((M.branch i).analytic k h₁).differentiableAt
  have hf (i : Labels r q) : ∀ᶠ s in 𝓝 k, (s,M.graph i s) ∈ locus (Energy.chart 1) r q :=
    eventually_of_mem (Icc_mem_nhds h₁.1 h₁.2) fun s h => (M.branch i).graph.mem s h
  exact ⟨_,(hd x).hasDerivAt.sub (hd y).hasDerivAt, hs _ _ k (mem_strip.mp h₂)
    (hd x) (hf x) (hd y) (hf y) (separated M x y hxy h₂)⟩

end CriticalAMO.Distortion
