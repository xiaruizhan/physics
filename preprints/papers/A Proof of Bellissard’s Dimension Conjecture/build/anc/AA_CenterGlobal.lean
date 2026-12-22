module

public import AA_CenterStrip
public import AA_CenterLocal
public import AA_GraphContinuation

/-! # Actual real-analytic center branches on full height segments -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Chambers
open Continuation RotationJet Filter Set Periodic Matrix
open Tangent (c0 p0 q0)
open Complex (I)
open scoped Topology NNReal ContDiff

variable {C : Chart} {q : ℕ} {a b r x y ε : ℝ} {L : ℝ≥0} {J : Set ℝ}

def locus (C : Chart) (r : ℝ) (q : ℕ) : Set (ℝ × ℝ) :=
  {p | C.surface p.2 p.1 ∧ value C r q p = 0}

structure Branch (C : Chart) (r : ℝ) (q : ℕ) (L : ℝ≥0) (a b x : ℝ) (g : ℝ → ℝ) : Prop where
  start : g a = x
  graph : SectionOn (locus C r q) (uIcc a b) g
  analytic : ∀ y ∈ uIoo a b, AnalyticAt ℝ g y
  trace : C.TraceGraph L r g a b
  unique : ∀ f, f a = x → SectionOn (locus C r q) (uIcc a b) f → EqOn g f (uIcc a b)

def SimpleAt (C : Chart) (r : ℝ) (q : ℕ) (y x : ℝ) : Prop :=
  (∀ᶠ p : ℝ × ℝ in 𝓝 (y,x), C.surface p.2 p.1) ∧ LocalGraph C r q x y

theorem SimpleAt.local (h : SimpleAt C r q y x) : Local (locus C r q) y x := by
  obtain ⟨hs,g,hg,hd,hz,hu⟩ := h
  have ht : Tendsto (fun t => (t,g t)) (𝓝 y) (𝓝 (y,x)) := by
    simpa [hg] using tendsto_id.prodMk_nhds hd.continuousAt
  exact ⟨g,hg, ((hd.eventually (by simp)).and ((ht.eventually hs).and hz)).mono
    (fun _ hp => ⟨hp.1.continuousAt, hp.2⟩), hu.mono fun _ he hp => he.mp hp.2⟩

theorem SimpleAt.analytic {g : ℝ → ℝ}
    (h : SimpleAt C r q y (g y)) (hg : SectionOn (locus C r q) (uIcc a b) g)
    (hy : y ∈ uIoo a b) : AnalyticAt ℝ g y := by
  obtain ⟨_, f, _, hd, _, hu⟩ := h
  have he := hg.agrees (Ioo_subset_Icc_self hy) (f := f)
    (hu.mono fun _ hq hp => hq.mp hp.2)
  rw [nhdsWithin_eq_nhds.mpr (show uIcc a b ∈ 𝓝 y from Icc_mem_nhds hy.1 hy.2)] at he
  exact hd.analyticAt.congr he.symm

theorem locus_closed
    (he : ContinuousOn (fun p : ℝ × ℝ => C.energy p.2 p.1) (uIcc a b ×ˢ univ))
    (hs : ContinuousOn (fun p : ℝ × ℝ => C.phase p.2 p.1) (uIcc a b ×ˢ univ))
    (r : ℝ) (q : ℕ) : IsClosed ((uIcc a b ×ˢ univ) ∩ locus C r q) := by
  let P := ↥(uIcc a b ×ˢ (univ : Set ℝ))
  let E := fun p : P => (C.energy p.val.2 p.val.1 : ℂ)
  let S := fun p : P => C.phase p.val.2 p.val.1
  let T := fun p : P => I*p.val.1
  have hE : Continuous E :=
    Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp he)
  have hS : Continuous S := continuousOn_iff_continuous_domRestrict.mp hs
  have hT : Continuous T := by unfold T; fun_prop
  have hsurf : Continuous (fun p => E p*S p*T p + (1-(T p)^2)*((S p)^2-1)) := by fun_prop
  let M := fun p : P => step (c0 (E p) (S p) (T p)) (p0 (T p)) (q0 (T p)) (root r) 1
  have hM (j : ℕ) : Continuous (fun p => M p j) := by
    apply continuous_matrix
    intro i l
    fin_cases i <;> fin_cases l <;> simp [M, step_eq, c0, p0, q0] <;> fun_prop
  have hD (n : ℕ) : Continuous (fun p => leftProduct (M p) n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih => exact (hM n).matrix_mul ih
  have hc : Continuous (fun p : P => value C r q p.val) :=
    (hD q).matrix_trace.add continuous_const
  apply (isClosed_uIcc.prod isClosed_univ).inter_preimage_val_iff.mp
  exact ((isClosed_eq hS.norm (continuous_const (y := (1:ℝ)))).inter
    (isClosed_eq hsurf (continuous_const (y := (0:ℂ))))).inter
      (isClosed_eq hc (continuous_const (y := (0:ℂ))))

theorem branch_of_simple
    (hc : IsClosed ((uIcc a b ×ˢ univ) ∩ locus C r q))
    (hl : ∀ y ∈ uIcc a b, ∀ v, (y,v) ∈ locus C r q → SimpleAt C r q y v)
    (ht : ∀ z ∈ uIcc a b, ∀ f, SectionOn (locus C r q) (uIcc a z) f →
      DifferentiableOn ℝ f (uIoo a z) → C.TraceGraph L r f a z)
    (ha : (a,x) ∈ locus C r q) : ∃ g, Branch C r q L a b x g := by
  have hs : ∀ y ∈ uIcc a b, ∀ v, (y,v) ∈ locus C r q → Local (locus C r q) y v :=
    fun y hy v hv => (hl y hy v hv).local
  have hd (z : ℝ) (hz : z ∈ uIcc a b) (f : ℝ → ℝ)
      (hf : SectionOn (locus C r q) (uIcc a z) f) : DifferentiableOn ℝ f (uIoo a z) := by
    intro t ht
    have ht' : t ∈ uIcc a z := Ioo_subset_Icc_self ht
    have hv := hl t (uIcc_subset_uIcc left_mem_uIcc hz ht') _ (hf.mem t ht')
    exact (hv.analytic hf ht).differentiableAt.differentiableWithinAt
  obtain ⟨g, hga, hg⟩ := continue_graph hc hs
    (fun z hz f hf => (ht z hz f hf (hd z hz f hf)).lip) ha
  refine ⟨g, hga, hg, ?_, ht b right_mem_uIcc g hg (hd _ right_mem_uIcc g hg), ?_⟩
  · intro y hy
    have h := Ioo_subset_Icc_self hy
    exact (hl y h _ (hg.mem y h)).analytic hg hy
  · intro f he hf
    exact hg.unique hf isPreconnected_uIcc left_mem_uIcc (hga.trans he.symm) hs

theorem angle_branches (hJ : IsCompact J) (hn : 0 ∉ J) :
    ∃ L : ℝ≥0, ∀ {a b r x : ℝ} {q : ℕ},
      0 < q → IsPrimitiveRoot (root r) q → uIcc a b ⊆ J →
      value Angle.chart r q (a,x) = 0 → ∃ g, Branch Angle.chart r q L a b x g := by
  obtain ⟨L,hL⟩ := Angle.strip_graph hJ hn
  refine ⟨L, ?_⟩
  intro a b r x q hq hη hi hx
  have hk (y : ℝ) (hy : y ∈ uIcc a b) : y ≠ 0 := fun he => hn (he ▸ hi hy)
  refine branch_of_simple ?_ ?_ ?_ ⟨Angle.surface (hk _ left_mem_uIcc) x, hx⟩
  · refine locus_closed ?_ (Angle.cp.comp continuous_snd).continuousOn r q
    intro p hp
    exact ((Angle.ce (hk _ hp.1) p.2).comp (f := Prod.swap)
      continuous_swap.continuousAt).continuousWithinAt
  · intro y hy v hv
    refine ⟨?_, local_angle hq hη (hk _ hy) hv.2⟩
    filter_upwards [continuousAt_fst.eventually (eventually_ne_nhds (hk _ hy))] with p hp
    exact Angle.surface hp _
  · intro z hz f hf hd
    exact hL hq hη (fun _ ht => hi (uIcc_subset_uIcc left_mem_uIcc hz (Ioo_subset_Icc_self ht)))
      hf.cont hd (fun t ht => (hf.mem t (Ioo_subset_Icc_self ht)).2)

theorem energy_branches (hε : ε^2 = 1) :
    ∃ L : ℝ≥0, ∀ {a b r x : ℝ} {q : ℕ},
      0 < q → IsPrimitiveRoot (root r) q → (∀ y ∈ uIcc a b, |y| ≤ 1/8) →
      (a,x) ∈ locus (Energy.chart ε) r q →
      ∃ g, Branch (Energy.chart ε) r q L a b x g := by
  obtain ⟨L, hL⟩ := Energy.strip_graph hε
  refine ⟨L, ?_⟩
  intro a b r x q hq hη hk ha
  refine branch_of_simple ?_ ?_ ?_ ha
  · exact locus_closed continuous_snd.continuousOn ((Energy.ct_s ε).comp
      continuous_swap).continuousOn r q
  · intro y hy v hv
    have h8 : |v| ≤ 8 := by
      have he := center_energy_lt_eight hq hη ((hk y hy).trans (by norm_num)) hv.1.2 hv.2
      simpa [Energy.chart] using he.le
    have hr := Energy.box_regular h8 (hk _ hy)
    refine ⟨?_, local_energy hq hη hε hr hv.2⟩
    have hc : Continuous (fun p : ℝ × ℝ => Energy.r p.2 p.1 ^ 2) :=
      (Energy.ct_r.comp continuous_swap).pow 2
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hr)] with p hp
    exact Energy.surface hε hp.le
  · intro z hz f hf hd
    exact hL hq hη (fun t ht => hk t (uIcc_subset_uIcc left_mem_uIcc hz (Ioo_subset_Icc_self ht)))
      hf.cont hd (fun t ht => (hf.mem t (Ioo_subset_Icc_self ht)).1)
        (fun t ht => (hf.mem t (Ioo_subset_Icc_self ht)).2)

end CriticalAMO.Chambers
