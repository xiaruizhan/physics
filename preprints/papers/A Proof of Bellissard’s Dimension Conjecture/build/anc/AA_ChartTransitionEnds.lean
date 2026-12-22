module

public import AA_ChartTransition

/-! # The two-term section test on the overlap (U44)

Write `k(T) = τ ℓ(τ)` with `τ² = T`. The complementary end conditions
are the vanishing of one coordinate at each end. Liouville applied to
the divided difference of k leaves exactly its two affine coefficients.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ChartTransition
open Matrix Filter Set FrameSection
open Tangent (Mat p0 q0)
open scoped Topology Matrix.Norms.Elementwise

variable {t τ : ℂ} {u v : Vec} {k g a : ℂ → Vec}

/-- Multiplication by τ removes the half pole at the upper end.  At
the other end one instead multiplies by τ⁻¹, i.e. takes `w k(1/w)`. -/
def Allowed (t : ℂ) (k : ℂ → Vec) : Prop :=
  Differentiable ℂ k ∧ (q0 t)ᵀ *ᵥ k 0 = 0 ∧
    ∃ g : ℂ → Vec, AnalyticAt ℂ g 0 ∧ (p0 t)ᵀ *ᵥ g 0 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = w • k w⁻¹

def HalfSection (t : ℂ) (a : ℂ → Vec) : Prop :=
  ∃ k : ℂ → Vec, Allowed t k ∧ ∀ τ, τ ≠ 0 → a τ = τ⁻¹ • k (τ^2)

theorem affine_of_infinity (hk : Differentiable ℂ k) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ w in 𝓝[≠] (0 : ℂ), g w = w • k w⁻¹) (z : ℂ) :
    k z = k 0 + z • g 0 := by
  have hd : Differentiable ℂ (dslope k 0) :=
    fun w => ((hk.analyticAt w).dslope 0).differentiableAt
  have hi : Tendsto (dslope k 0) (cocompact ℂ) (𝓝 (g 0)) := by
    rw [← Metric.cobounded_eq_cocompact]
    have hl := (hg.continuousAt.tendsto.comp tendsto_inv₀_cobounded).sub
      (tendsto_inv₀_cobounded.smul (tendsto_const_nhds (x := k 0)))
    rw [zero_smul,sub_zero] at hl
    apply hl.congr'
    filter_upwards [tendsto_inv₀_cobounded'.eventually he,
      tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with w hw hw'
    have hn : w ≠ 0 := by simpa using (show w⁻¹ ≠ 0 from hw')
    simp only [Function.comp_apply,hw,inv_inv,dslope_of_ne _ hn,slope_def_module,sub_zero,smul_sub]
  have ha := sub_smul_dslope k 0 z
  rw [sub_zero,hd.apply_eq_of_tendsto_cocompact z hi] at ha
  rw [ha]
  abel

theorem allowed_iff :
    Allowed t k ↔ ∃ u v : Vec, (q0 t)ᵀ *ᵥ u = 0 ∧ (p0 t)ᵀ *ᵥ v = 0 ∧
      ∀ z, k z = u + z • v := by
  constructor
  · rintro ⟨hk,hq,g,hg,hp,he⟩
    exact ⟨k 0,g 0,hq,hp,affine_of_infinity hk hg he⟩
  · rintro ⟨u,v,hq,hp,he⟩
    rw [show k = fun z => u + z • v from funext he]
    refine ⟨by fun_prop,by simpa using hq,fun w => w • u + v,by fun_prop,by simpa using hp,?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw
    simp [smul_add,smul_inv_smul₀ (show w ≠ 0 from hw)]

theorem section_iff :
    HalfSection t a ↔ ∃ u v : Vec, (q0 t)ᵀ *ᵥ u = 0 ∧ (p0 t)ᵀ *ᵥ v = 0 ∧
      ∀ τ, τ ≠ 0 → a τ = τ⁻¹ • u + τ • v := by
  constructor
  · rintro ⟨k,hk,ha⟩
    obtain ⟨u,v,hq,hp,he⟩ := allowed_iff.mp hk
    refine ⟨u,v,hq,hp,fun τ hτ => ?_⟩
    rw [ha τ hτ,he,smul_add,smul_smul,pow_two,inv_mul_cancel_left₀ hτ]
  · rintro ⟨u,v,hq,hp,ha⟩
    refine ⟨fun z => u + z • v,allowed_iff.mpr ⟨u,v,hq,hp,fun _ => rfl⟩,fun τ hτ => ?_⟩
    rw [ha τ hτ,smul_add,smul_smul,pow_two,inv_mul_cancel_left₀ hτ]

theorem kernel_q (t : ℂ) (u : Vec) : (q0 t)ᵀ *ᵥ u = 0 ↔ u 0 = 0 := by
  constructor
  · intro h
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,q0] using congrFun h 0
  · intro h
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,q0,h]

theorem kernel_p (t : ℂ) (v : Vec) : (p0 t)ᵀ *ᵥ v = 0 ↔ v 0 + t * v 1 = 0 := by
  constructor
  · intro h
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p0] using congrFun h 0
  · intro h
    funext i
    fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,p0,h]

theorem L_sections (t : ℂ) (j : Fin 2) : HalfSection t (fun τ => (L t τ).col j) := by
  apply section_iff.mpr
  fin_cases j
  · refine ⟨![0,1],0,(kernel_q _ _).mpr rfl,by simp,fun τ _ => ?_⟩
    funext i
    fin_cases i <;> simp [L,Matrix.col]
  · refine ⟨0,![-t,1],by simp,(kernel_p _ _).mpr (by simp),fun τ _ => ?_⟩
    funext i
    fin_cases i <;> simp [L,Matrix.col,mul_comm]

theorem harper_degenerate (ha : HalfSection 0 a) (hτ : τ ≠ 0) : a τ 0 = 0 := by
  obtain ⟨u,v,hu,hv,he⟩ := section_iff.mp ha
  rw [kernel_q] at hu
  rw [kernel_p] at hv
  simp at hv
  simp [he τ hτ,hu,hv]

/-- In the ordinary trivialization the complementary chart has a
global frame precisely off the Harper locus. -/
theorem overlap_iff (t : ℂ) :
    (∃ F : ℂ → Mat, (∀ j, HalfSection t (fun τ => (F τ).col j)) ∧
      ∀ τ, τ ≠ 0 → (F τ).det ≠ 0) ↔ t ≠ 0 := by
  constructor
  · rintro ⟨F,hF,hd⟩ rfl
    have h₀ : F 1 0 0 = 0 := harper_degenerate (hF 0) one_ne_zero
    have h₁ : F 1 0 1 = 0 := harper_degenerate (hF 1) one_ne_zero
    exact hd 1 one_ne_zero (by simp [det_fin_two,h₀,h₁])
  · intro ht
    exact ⟨L t,L_sections t,fun _ hτ => (det_L _ hτ).trans_ne ht⟩

/-! ## Recovering the two kernel tests from the end trivializations -/

variable {W : ℂ → Mat} {i : Fin 2} {R : Mat}

def coordinate (i : Fin 2) (x y : ℂ) : Mat :=
  Matrix.diagonal (fun j => if j = i then x else y)

theorem coordinate_apply (i j : Fin 2) (x y : ℂ) (v : Vec) :
    (coordinate i x y *ᵥ v) j = (if j = i then x else y) * v j := by
  exact Matrix.mulVec_diagonal _ _ _

/-- The component indexed by i must be divisible by the local
parameter in order to extend through the modified cap. -/
def AtEnd (i : Fin 2) (W : ℂ → Mat) (k : ℂ → Vec) : Prop :=
  ∃ g : ℂ → Vec, AnalyticAt ℂ g 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), W w *ᵥ k w = coordinate i w 1 *ᵥ g w

theorem atEnd_iff_component (hW : AnalyticAt ℂ W 0) (hk : AnalyticAt ℂ k 0) :
    AtEnd i W k ↔ (W 0 *ᵥ k 0) i = 0 := by
  let f (w : ℂ) := W w *ᵥ k w
  have hf : AnalyticAt ℂ f 0 := SmoothCylinder.analytic_mulVec hW hk
  have hfi (j) := (analyticAt_pi_iff (f := fun j w => f w j)).mp hf j
  constructor
  · rintro ⟨g,hg,he⟩
    have hgi := (analyticAt_pi_iff (f := fun j w => g w j)).mp hg i
    have h₁ : Tendsto (fun w => f w i) (𝓝[≠] (0:ℂ)) (𝓝 (f 0 i)) :=
      (hfi i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h₂ : Tendsto (fun w => w * g w i) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
      simpa using! (continuousAt_id.mul hgi.continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    refine tendsto_nhds_unique h₁ (h₂.congr' ?_)
    filter_upwards [he] with w hw
    simp [f,hw,coordinate_apply]
  · intro hi
    let g (w : ℂ) (j : Fin 2) :=
      if j = i then dslope (fun z => f z i) 0 w else f w j
    refine ⟨g,?_,.of_forall ?_⟩
    · apply AnalyticAt.pi (f := fun j z => g z j)
      intro j
      by_cases hj : j = i
      · simpa [g,hj] using (hfi i).dslope 0
      · simpa [g,hj] using hfi j
    · intro w
      funext j
      rw [coordinate_apply]
      by_cases hj : j = i
      · subst j
        have he := sub_smul_dslope (fun z => f z i) 0 w
        simpa [g,f,hi] using he.symm
      · simp [hj,g,f]

theorem atEnd_iff_kernel (hW : AnalyticAt ℂ W 0) (h₀ : (W 0).det ≠ 0)
    (he : W 0 * R = coordinate i 1 0 * W 0)
    (hk : AnalyticAt ℂ k 0) : AtEnd i W k ↔ R *ᵥ k 0 = 0 := by
  rw [atEnd_iff_component hW hk]
  constructor
  · intro hz
    apply mulVec_injective_of_det_ne_zero h₀
    rw [mulVec_mulVec,he,← mulVec_mulVec,mulVec_zero]
    funext j
    by_cases hj : j = i <;> simp [coordinate_apply,hj,hz]
  · intro hz
    have hx := congrArg (fun x : Vec => W 0 *ᵥ x) hz
    change W 0 *ᵥ R *ᵥ k 0 = W 0 *ᵥ (0 : Vec) at hx
    rw [mulVec_mulVec,he,← mulVec_mulVec,mulVec_zero] at hx
    simpa [coordinate_apply] using congrFun hx i

theorem coordinate_smul (i : Fin 2) {x : ℂ} (hx : x ≠ 0) :
    (-x) • coordinate i (-x⁻¹) (-x) = coordinate i 1 (x^2) := by
  unfold coordinate
  rw [← Matrix.diagonal_smul]
  congr 1
  funext j
  by_cases h : j = i <;> simp [h,hx,sq]

theorem coordinate_analytic {f g : ℂ → ℂ} (i : Fin 2)
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    AnalyticAt ℂ (fun w => coordinate i (f w) (g w)) 0 := by
  apply AnalyticAt.pi (f := fun j w => coordinate i (f w) (g w) j)
  intro j
  apply AnalyticAt.pi (f := fun k w => coordinate i (f w) (g w) j k)
  intro k
  by_cases hjk : j = k
  · subst k
    by_cases hji : j = i <;> simp [coordinate,hji,hf,hg]
  · simp [coordinate,Matrix.diagonal_apply_ne _ hjk]
    exact analyticAt_const

/-- Cancel the pole before taking the value at the center of the cap. -/
theorem leading {C P : Mat} {ρ : ℂ} (hW : AnalyticAt ℂ W 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), W x * (C - x • P - x⁻¹ • R) =
      coordinate i (-x⁻¹) (-x) * W (ρ*x)) :
    W 0 * R = coordinate i 1 0 * W 0 := by
  have hl : AnalyticAt ℂ (fun x => W x * (R - x • C + x^2 • P)) 0 :=
    RealUpper.analytic_matrix_mul hW (by fun_prop)
  have hr : AnalyticAt ℂ (fun x => coordinate i 1 (x^2) * W (ρ*x)) 0 :=
    RealUpper.analytic_matrix_mul (coordinate_analytic i analyticAt_const (by fun_prop))
      (hW.comp_of_eq (f := fun x => ρ*x) (by fun_prop) (mul_zero _))
  have hx : ∀ᶠ x in 𝓝[≠] (0 : ℂ),
      W x * (R - x • C + x^2 • P) = coordinate i 1 (x^2) * W (ρ*x) := by
    filter_upwards [he,self_mem_nhdsWithin] with x hx hn
    have hn' : x ≠ 0 := hn
    have hp : R - x • C + x^2 • P = (-x) • (C - x • P - x⁻¹ • R) := by
      rw [neg_smul,smul_sub,smul_sub,smul_smul,smul_inv_smul₀ hn',sq]
      abel
    rw [hp,mul_smul_comm,hx,← smul_mul_assoc,coordinate_smul i hn']
  simpa using tendsto_nhds_unique_of_eventuallyEq
    (hl.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hx

theorem det_analytic (hW : AnalyticAt ℂ W 0) :
    AnalyticAt ℂ (fun w => (W w).det) 0 := by
  have h (i j) := (analyticAt_pi_iff (f := fun j x => W x i j)).mp
    ((analyticAt_pi_iff (f := fun i x => W x i)).mp hW i) j
  simp only [det_fin_two]
  exact ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))

theorem inverse_analytic (hW : AnalyticAt ℂ W 0) (h₀ : (W 0).det ≠ 0) :
    AnalyticAt ℂ (fun w => (W w)⁻¹) 0 := by
  have h (i j) := (analyticAt_pi_iff (f := fun j x => W x i j)).mp
    ((analyticAt_pi_iff (f := fun i x => W x i)).mp hW i) j
  have hi := (det_analytic hW).inv h₀
  apply AnalyticAt.pi (f := fun i w => (W w)⁻¹ i)
  intro i
  apply AnalyticAt.pi (f := fun j w => (W w)⁻¹ i j)
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def,Ring.inverse_eq_inv,adjugate_fin_two]
  exacts [hi.mul (h 1 1), (hi.mul (h 0 1)).neg, (hi.mul (h 1 0)).neg, hi.mul (h 0 0)]

theorem AtEnd.congr (hk : AtEnd i W k) (he : k =ᶠ[𝓝[≠] (0 : ℂ)] g) : AtEnd i W g := by
  obtain ⟨v,hv,hk⟩ := hk
  refine ⟨v,hv,?_⟩
  filter_upwards [hk,he] with z hz he'
  rwa [← he']

theorem AtEnd.extend (hk : AtEnd i W k) (hW : AnalyticAt ℂ W 0)
    (h₀ : (W 0).det ≠ 0) :
    ∃ g : ℂ → Vec, AnalyticAt ℂ g 0 ∧ k =ᶠ[𝓝[≠] (0 : ℂ)] g := by
  obtain ⟨v,hv,hk⟩ := hk
  refine ⟨_,SmoothCylinder.analytic_mulVec (inverse_analytic hW h₀)
    (SmoothCylinder.analytic_mulVec
      (coordinate_analytic (g := fun _ => 1) i analyticAt_id analyticAt_const) hv),?_⟩
  have hd := (det_analytic hW).continuousAt
  filter_upwards [hk,(hd.eventually_ne h₀).filter_mono nhdsWithin_le_nhds] with x hx hd'
  rw [id_eq,← hx,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd'),one_mulVec]

/-- The leading projection is a consequence of the end translation,
not an extra assumption on the section itself. -/
structure EndGerm (i : Fin 2) (R : Mat) (W : ℂ → Mat) : Prop where
  analytic : AnalyticAt ℂ W 0
  inv : (W 0).det ≠ 0
  pole : W 0 * R = coordinate i 1 0 * W 0

theorem EndGerm.of_shift {C P : Mat} {ρ : ℂ} (hW : AnalyticAt ℂ W 0)
    (h₀ : (W 0).det ≠ 0)
    (he : ∀ᶠ x in 𝓝[≠] (0 : ℂ), W x * (C - x • P - x⁻¹ • R) =
      coordinate i (-x⁻¹) (-x) * W (ρ*x)) : EndGerm i R W :=
  ⟨hW,h₀,leading hW he⟩

theorem EndGerm.atEnd_iff (hW : EndGerm i R W) (hk : AnalyticAt ℂ k 0) :
    AtEnd i W k ↔ R *ᵥ k 0 = 0 :=
  atEnd_iff_kernel hW.analytic hW.inv hW.pole hk

theorem AtEnd.entire (h : AtEnd i W k) (hW : EndGerm i R W)
    (hk : ∀ z, z ≠ 0 → DifferentiableAt ℂ k z) :
    ∃ K : ℂ → Vec, Differentiable ℂ K ∧ R *ᵥ K 0 = 0 ∧
      ∀ z, z ≠ 0 → k z = K z := by
  obtain ⟨f,hf,he⟩ := h.extend hW.analytic hW.inv
  let K := Function.update k 0 (f 0)
  have hK (z : ℂ) (hz : z ≠ 0) : k z = K z := (Function.update_of_ne hz _ _).symm
  have hfK : f =ᶠ[𝓝 0] K := by
    rw [Filter.EventuallyEq,eventually_nhdsWithin_iff] at he
    filter_upwards [he] with z hz
    by_cases hn : z = 0
    · simp [hn,K]
    exact (hz hn).symm.trans (hK z hn)
  have ha := hf.congr hfK
  refine ⟨K,?_,(hW.atEnd_iff ha).mp (h.congr ?_),hK⟩
  · intro z
    by_cases hz : z = 0
    · exact hz.symm ▸ ha.differentiableAt
    apply (hk z hz).congr_of_eventuallyEq
    filter_upwards [continuousAt_id.eventually_ne hz] with w hw
    exact (hK w hw).symm
  · filter_upwards [self_mem_nhdsWithin] with w hw
    exact hK w hw

variable {V : ℂ → Mat}

/-- A column on the punctured cylinder, tested directly in the
modified upper and lower gauges. No growth bounds or values at the
two cap centers are assumed. -/
def ChartSection (W V : ℂ → Mat) (a : ℂ → Vec) : Prop :=
  ∃ k : ℂ → Vec, (∀ z, z ≠ 0 → DifferentiableAt ℂ k z) ∧ AtEnd 1 W k ∧
    AtEnd 0 V (fun w => w • k w⁻¹) ∧ ∀ τ, τ ≠ 0 → a τ = τ⁻¹ • k (τ^2)

theorem chartSection_iff (hW : EndGerm 1 (q0 t)ᵀ W) (hV : EndGerm 0 (p0 t)ᵀ V) :
    ChartSection W V a ↔ HalfSection t a := by
  constructor
  · rintro ⟨k,hk,h₁,h₂,he⟩
    obtain ⟨K,hK,hq,heK⟩ := h₁.entire hW hk
    obtain ⟨g,hg,heg⟩ := h₂.extend hV.analytic hV.inv
    have hp := (hV.atEnd_iff hg).mp (h₂.congr heg)
    refine ⟨K,⟨hK,hq,g,hg,hp,?_⟩,fun τ hτ => ?_⟩
    · filter_upwards [heg,self_mem_nhdsWithin] with w hew hw
      rw [← heK _ (inv_ne_zero (show w ≠ 0 from hw))]
      exact hew.symm
    rw [he τ hτ,heK _ (pow_ne_zero 2 hτ)]
  · rintro ⟨k,⟨hk,hq,g,hg,hp,he⟩,ha⟩
    exact ⟨k,fun z _ => hk z,(hW.atEnd_iff (hk.analyticAt _)).mpr hq,
      ((hV.atEnd_iff hg).mpr hp).congr he,ha⟩

theorem chart_overlap_iff (hW : EndGerm 1 (q0 t)ᵀ W) (hV : EndGerm 0 (p0 t)ᵀ V) :
    (∃ F : ℂ → Mat, (∀ j, ChartSection W V (fun τ => (F τ).col j)) ∧
      ∀ τ, τ ≠ 0 → (F τ).det ≠ 0) ↔ t ≠ 0 := by
  simp_rw [chartSection_iff hW hV]
  exact overlap_iff t

end CriticalAMO.ChartTransition
