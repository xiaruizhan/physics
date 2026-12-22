module

public import AA_Secant

/-! # Continuation of simple graphs across a real compact interval

Local uniqueness and a uniform Lipschitz bound prevent escape.  This
argument works on the line, including the universal cover of a circle. -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Continuation
open Filter Set
open scoped Topology NNReal

variable {G : Set (ℝ × ℝ)} {a b x y z : ℝ} {g : ℝ → ℝ} {L : ℝ≥0}

structure SectionOn (G : Set (ℝ × ℝ)) (s : Set ℝ) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g s
  mem : ∀ t ∈ s, (t,g t) ∈ G

def Reach (G : Set (ℝ × ℝ)) (a x : ℝ) : Set ℝ :=
  {y | ∃ g, g a = x ∧ SectionOn G (uIcc a y) g}

def Local (G : Set (ℝ × ℝ)) (a x : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g a = x ∧ (∀ᶠ t in 𝓝 a, ContinuousAt g t ∧ (t,g t) ∈ G) ∧
    (∀ᶠ p in 𝓝 (a,x), p ∈ G → g p.1 = p.2)

private theorem same_side (a y : ℝ) :
    ∀ᶠ z in 𝓝 y, z ∈ uIcc a y ∨ y ∈ uIcc a z := by
  rcases lt_trichotomy a y with h|h|h
  · filter_upwards [lt_mem_nhds h] with z hz
    simp only [mem_uIcc]
    grind
  · subst y
    exact .of_forall fun _ => .inr left_mem_uIcc
  · filter_upwards [gt_mem_nhds h] with z hz
    simp only [mem_uIcc]
    grind

theorem SectionOn.extend {f : ℝ → ℝ} (hg : SectionOn G (uIcc a y) g) (ha : g a = x)
    (hf : SectionOn G (uIcc y z) f) (he : f y = g y)
    (ho : z ∈ uIcc a y ∨ y ∈ uIcc a z) : z ∈ Reach G a x := by
  classical
  rcases ho with hz | hy
  · have hi := uIcc_subset_uIcc left_mem_uIcc hz
    exact ⟨g, ha, hg.cont.mono hi, fun t ht => hg.mem t (hi ht)⟩
  let F := (uIcc a y).piecewise g f
  have h₁ : EqOn F g (uIcc a y) := fun _ ht => piecewise_eq_of_mem _ _ _ ht
  have h₂ : EqOn F f (uIcc y z) := by
    intro t ht
    by_cases h : t ∈ uIcc a y
    · have : t = y := by simp only [mem_uIcc] at *; grind
      rw [h₁ h, this, he]
    · exact piecewise_eq_of_notMem _ _ _ h
  have hF := (hg.cont.congr h₁).union_of_isClosed (hf.cont.congr h₂) isClosed_uIcc isClosed_uIcc
  refine ⟨F, (h₁ left_mem_uIcc).trans ha, hF.mono uIcc_subset_uIcc_union_uIcc, ?_⟩
  intro t ht
  rcases (uIcc_subset_uIcc_union_uIcc (b := y)) ht with h|h
  · rw [h₁ h]; exact hg.mem _ h
  · rw [h₂ h]; exact hf.mem _ h

theorem Local.nearby (hl : Local G y x) :
    ∃ f, f y = x ∧ (∀ᶠ z in 𝓝 y, SectionOn G (uIcc y z) f) ∧
      (∀ᶠ p in 𝓝 (y,x), p ∈ G → f p.1 = p.2) := by
  obtain ⟨f, he, hcont, hu⟩ := hl
  obtain ⟨l,u,hy,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hcont
  refine ⟨f, he, ?_, hu⟩
  filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
  have hi := ordConnected_Ioo.uIcc_subset hy hz
  exact ⟨fun _ ht => (hsub (hi ht)).1.continuousWithinAt, fun _ ht => (hsub (hi ht)).2⟩

theorem reach_mem_interior (hy : y ∈ Reach G a x) (hl : ∀ v, (y,v) ∈ G → Local G y v) :
    y ∈ interior (Reach G a x) := by
  obtain ⟨g, ha, hg⟩ := hy
  obtain ⟨f, he, hf, _⟩ := (hl (g y) (hg.mem y right_mem_uIcc)).nearby
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hf, same_side a y] with z hz ho
  exact hg.extend ha hz he ho

theorem reach_limit
    (hc : IsClosed ((uIcc a b ×ˢ univ) ∩ G))
    (hl : ∀ v, (y,v) ∈ G → Local G y v)
    (hb : ∀ z ∈ uIcc a b, ∀ f, SectionOn G (uIcc a z) f → LipschitzOnWith L f (uIcc a z))
    (hy : y ∈ closure (uIcc a b ∩ Reach G a x)) : y ∈ Reach G a x := by
  obtain ⟨t, ht, hty⟩ := mem_closure_iff_seq_limit.mp hy
  choose f ha hf using (fun n => show ∃ f, f a = x ∧ SectionOn G (uIcc a (t n)) f from
    (ht n).2)
  let v := fun n => f n (t n)
  have hbound (n : ℕ) : v n ∈ Metric.closedBall x ((L:ℝ) * dist a b) := by
    rw [Metric.mem_closedBall, ← ha n, dist_comm]
    exact ((hb _ (ht n).1 _ (hf n)).dist_le_mul _ left_mem_uIcc _ right_mem_uIcc).trans
      (mul_le_mul_of_nonneg_left (Real.dist_left_le_of_mem_uIcc (ht n).1) L.coe_nonneg)
  obtain ⟨w, _, φ, hφ, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq hbound
  have hT := hty.comp hφ.tendsto_atTop
  have hp := hT.prodMk_nhds hv
  have hw : (y,w) ∈ G := (hc.mem_of_tendsto hp (.of_forall fun n =>
    ⟨⟨(ht (φ n)).1, mem_univ _⟩,(hf (φ n)).mem _ right_mem_uIcc⟩)).2
  obtain ⟨g, _, hg, hu⟩ := (hl _ hw).nearby
  obtain ⟨n, hs, hside, he⟩ :=
    ((hT.eventually hg).and ((hT.eventually (same_side a y)).and (hp.eventually hu))).exists
  rw [uIcc_comm] at hs
  exact (hf (φ n)).extend (ha (φ n)) hs (he ((hf (φ n)).mem _ right_mem_uIcc)) hside.symm

theorem continue_graph
    (hc : IsClosed ((uIcc a b ×ˢ univ) ∩ G))
    (hl : ∀ y ∈ uIcc a b, ∀ v, (y,v) ∈ G → Local G y v)
    (hb : ∀ z ∈ uIcc a b, ∀ f, SectionOn G (uIcc a z) f → LipschitzOnWith L f (uIcc a z))
    (ha : (a,x) ∈ G) : ∃ f, f a = x ∧ SectionOn G (uIcc a b) f := by
  have hs : a ∈ Reach G a x :=
    ⟨fun _ => x, rfl, continuousOn_const, by simpa using ha⟩
  let U := interior (Reach G a x)
  let V := (closure (uIcc a b ∩ Reach G a x))ᶜ
  have hsub : uIcc a b ⊆ U ∪ V := by
    intro t ht
    by_cases hv : t ∈ V
    · exact Or.inr hv
    · have hh : t ∈ closure (uIcc a b ∩ Reach G a x) := not_not.mp hv
      exact Or.inl (reach_mem_interior (reach_limit hc (hl t ht) hb hh) (hl t ht))
  by_contra h
  have hv : b ∈ V := (hsub right_mem_uIcc).resolve_left (fun h' => h (interior_subset h'))
  obtain ⟨t, ht, hu, hv⟩ := isPreconnected_uIcc U V isOpen_interior isClosed_closure.isOpen_compl
    hsub ⟨a, left_mem_uIcc, reach_mem_interior hs (hl a left_mem_uIcc)⟩
      ⟨b, right_mem_uIcc, hv⟩
  exact hv (subset_closure ⟨ht, interior_subset hu⟩)

theorem SectionOn.agrees {s : Set ℝ} {f : ℝ → ℝ} (hg : SectionOn G s g) (ha : a ∈ s)
    (hu : ∀ᶠ p in 𝓝 (a,g a), p ∈ G → f p.1 = p.2) : g =ᶠ[𝓝[s] a] f := by
  have ht : Tendsto (fun t => (t,g t)) (𝓝[s] a) (𝓝 (a,g a)) :=
    continuousWithinAt_id.prodMk_nhds (hg.cont a ha)
  filter_upwards [ht.eventually hu, self_mem_nhdsWithin] with t h ht
  exact (h (hg.mem t ht)).symm

theorem SectionOn.unique {s : Set ℝ} {f : ℝ → ℝ} (hg : SectionOn G s g)
    (hf : SectionOn G s f) (hs : IsPreconnected s) (ha : a ∈ s) (he : g a = f a)
    (hl : ∀ y ∈ s, ∀ v, (y,v) ∈ G → Local G y v) : EqOn g f s := by
  let := isPreconnected_iff_preconnectedSpace.mp hs
  let E := {t : s | g t.val = f t.val}
  have hcg := continuousOn_iff_continuous_domRestrict.mp hg.cont
  have hcf := continuousOn_iff_continuous_domRestrict.mp hf.cont
  have ho : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨u, _, _, hu⟩ := hl _ t.property _ (hg.mem _ t.property)
    have hT : Tendsto (fun p : s => (p.val,g p.val)) (𝓝 t) (𝓝 (t.val,g t.val)) :=
      continuous_subtypeVal.continuousAt.prodMk_nhds hcg.continuousAt
    have hT' : Tendsto (fun p : s => (p.val,f p.val)) (𝓝 t) (𝓝 (t.val,g t.val)) := by
      rw [show g t.val = f t.val from ht]
      exact continuous_subtypeVal.continuousAt.prodMk_nhds hcf.continuousAt
    filter_upwards [hT.eventually hu, hT'.eventually hu] with p h₁ h₂
    exact (h₁ (hg.mem _ p.property)).symm.trans (h₂ (hf.mem _ p.property))
  have hc : IsClosed E := isClosed_eq hcg hcf
  have heq : E = univ := IsClopen.eq_univ ⟨hc,ho⟩ ⟨⟨a,ha⟩,he⟩
  intro t ht
  exact show (⟨t,ht⟩ : s) ∈ E from heq.symm ▸ mem_univ _

end CriticalAMO.Continuation
