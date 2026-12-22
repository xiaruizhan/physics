module

public import AA_PhaseWinding
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible

/-! # Zero winding along nonvanishing homotopies -/

@[expose] public section
noncomputable section
namespace CriticalAMO.PlaneWind
open Complex Set Metric RealWinding
open scoped Topology Real

theorem homotopy {H : ℝ × ℝ → ℂ} {a : ℝ}
    (hc : Continuous H) (hn : ∀ p, H p ≠ 0)
    (hp : ∀ s x, H (s,x+a) = H (s,x))
    (hw : ZeroWind a (fun x => H (0,x))) :
    ZeroWind a (fun x => H (1,x)) := by
  have h : IsSimplyConnected (univ : Set (ℝ × ℝ)) := by
    let := (convex_univ (𝕜 := ℝ) (E := ℝ × ℝ)).contractibleSpace Set.univ_nonempty
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set (ℝ × ℝ)))
  obtain ⟨L,hL',he'⟩ := Complex.exists_continuousOn_eqOn_exp_comp h isOpen_univ
    hc.continuousOn (by rintro ⟨x,-,hx⟩; exact hn x hx)
  have hL := continuousOn_univ.mp hL'
  have he (p : ℝ × ℝ) : exp (L p) = H p := he' (mem_univ _)
  obtain ⟨g,hg,hg',he₀⟩ := hw
  have hstart (x : ℝ) : L (0,x+a) = L (0,x) := by
    have heq (t : ℝ) : exp (L (0,t)-g t) = 1 := by
      rw [exp_sub,he,he₀,div_self (hn _)]
    have ha := log_const (f := fun t => L (0,t)-g t) (by fun_prop) heq (x+a) x
    rw [hg' x] at ha
    exact sub_left_inj.mp ha
  refine ⟨fun x => L (1,x),by fun_prop,?_,fun x => he _⟩
  intro x
  have heq (s : ℝ) : exp (L (s,x+a)-L (s,x)) = 1 := by
    rw [exp_sub,he,hp,he,div_self (hn _)]
  have ha := log_const (f := fun s => L (s,x+a)-L (s,x)) (by fun_prop) heq 1 0
  rw [hstart,sub_self] at ha
  exact sub_eq_zero.mp ha

def shrink (s : ℝ) : ℝ := max 0 (min 1 s)

@[fun_prop] theorem shrink_cont : Continuous shrink := by unfold shrink; fun_prop

@[simp] theorem shrink_zero : shrink 0 = 0 := by simp [shrink]
@[simp] theorem shrink_one : shrink 1 = 1 := by simp [shrink]
theorem shrink_nonneg (s : ℝ) : 0 ≤ shrink s := le_max_left _ _
theorem shrink_le (s : ℝ) : shrink s ≤ 1 := max_le zero_le_one (min_le_left _ _)

def rim (r t : ℝ) : ℂ := circleMap 0 r t

@[fun_prop] theorem rim_cont (r : ℝ) : Continuous (rim r) := continuous_circleMap 0 r

theorem rim_norm {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖rim r t‖ = r := by
  simpa [mem_sphere,rim] using circleMap_mem_sphere 0 hr.le t

theorem rim_anti (r t : ℝ) : rim r (t+π) = -rim r t := by
  simp [rim,circleMap_zero,add_mul,exp_add,exp_pi_mul_I]

theorem rim_period (r t : ℝ) : rim r (t+2*π) = rim r t := by
  rw [two_mul,← add_assoc,rim_anti,rim_anti,neg_neg]

variable {f : ℂ → ℂ} {x y : ℂ} {r : ℝ}

def radial (x : ℂ) (r : ℝ) (p : ℝ × ℝ) : ℂ := x + shrink p.1 • rim r p.2

@[fun_prop] theorem radial_cont (x : ℂ) (r : ℝ) : Continuous (radial x r) := by
  unfold radial; fun_prop

theorem radial_mem (x : ℂ) (hr : 0 < r) (p : ℝ × ℝ) : radial x r p ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,radial,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (shrink_nonneg _),rim_norm hr]
  exact mul_le_of_le_one_left hr.le (shrink_le _)

theorem zero_missing (hr : 0 < r) (hc : ContinuousOn f (closedBall x r))
    (hy : y ∉ f '' closedBall x r) :
    ZeroWind (2*π) (fun t => f (x+rim r t) - y) := by
  let H := fun p : ℝ × ℝ => f (radial x r p) - y
  have hc' : Continuous H :=
    (hc.comp_continuous (radial_cont x r) (radial_mem x hr)).sub continuous_const
  have hn (p : ℝ × ℝ) : H p ≠ 0 := sub_ne_zero.mpr (fun he => hy ⟨_,radial_mem x hr p,he⟩)
  have hp (s t : ℝ) : H (s,t+2*π) = H (s,t) := by simp only [H,radial,rim_period]
  have hw : ZeroWind (2*π) (fun t => H (0,t)) := by
    refine ⟨fun _ => log (H (0,0)),continuous_const,fun _ => rfl,fun t => ?_⟩
    rw [exp_log (hn _)]
    simp [H,radial]
  simpa [H,radial] using homotopy hc' hn hp hw

theorem rim_mem (x : ℂ) (hr : 0 < r) (t : ℝ) : x+rim r t ∈ sphere x r := by
  rw [mem_sphere,dist_eq_norm,add_sub_cancel_left,rim_norm hr]

theorem rim_continuous (hr : 0 < r) (hc : ContinuousOn f (closedBall x r)) :
    Continuous (fun p : ℝ × ℝ => f (x + rim r p.2)) :=
  hc.comp_continuous (by fun_prop) (fun p => sphere_subset_closedBall (rim_mem x hr p.2))

def segment (x y : ℂ) (s : ℝ) := x + shrink (1-s) • (y-x)

theorem displace (hr : 0 < r) (hc : ContinuousOn f (closedBall x r))
    {ε : ℝ} (he : ball (f x) ε ⊆ (f '' sphere x r)ᶜ)
    (hd : y ∈ ball (f x) ε) (hy : y ∉ f '' closedBall x r) :
    ZeroWind (2*π) (fun t => f (x+rim r t) - f x) := by
  let H := fun p : ℝ × ℝ => f (x+rim r p.2) - segment (f x) y p.1
  have hc' : Continuous H := (rim_continuous hr hc).sub (by unfold segment; fun_prop)
  have hn (p : ℝ × ℝ) : H p ≠ 0 := by
    have hd' : segment (f x) y p.1 ∈ ball (f x) ε := by
      rw [mem_ball,dist_eq_norm,segment,add_sub_cancel_left,norm_smul,
        Real.norm_of_nonneg (shrink_nonneg _)]
      rw [mem_ball,dist_eq_norm] at hd
      exact (mul_le_of_le_one_left (norm_nonneg _) (shrink_le _)).trans_lt hd
    exact sub_ne_zero.mpr (fun he' => he hd' ⟨_,rim_mem x hr p.2,he'⟩)
  have hp (s t : ℝ) : H (s,t+2*π) = H (s,t) := by simp only [H,rim_period]
  have hw : ZeroWind (2*π) (fun t => H (0,t)) := by
    simpa [H,segment] using zero_missing hr hc hy
  simpa [H,segment] using homotopy hc' hn hp hw

theorem antipodal (hr : 0 < r) (hc : ContinuousOn f (closedBall x r))
    (hi : InjOn f (closedBall x r)) :
    ¬ ZeroWind (2*π) (fun t => f (x+rim r t) - f x) := by
  intro hz
  let H := fun p : ℝ × ℝ => f (x+rim r p.2) - f (radial x r (p.1,p.2+π))
  have hc' : Continuous H := (rim_continuous hr hc).sub
    ((hc.comp_continuous (radial_cont x r) (radial_mem x hr)).comp
      (show Continuous (fun p : ℝ × ℝ => (p.1,p.2+π)) by fun_prop))
  have hn (p : ℝ × ℝ) : H p ≠ 0 := by
    intro he
    have hh := hi (sphere_subset_closedBall (rim_mem x hr p.2))
      (radial_mem x hr (p.1,p.2+π)) (sub_eq_zero.mp he)
    simp only [radial,rim_anti,smul_neg,add_right_inj] at hh
    have ht : (1+shrink p.1) • rim r p.2 = 0 := by
      rw [add_smul,one_smul,←sub_neg_eq_add,sub_eq_zero]
      exact hh
    exact smul_ne_zero (by linarith [shrink_nonneg p.1] : 1+shrink p.1 ≠ 0)
      (norm_ne_zero_iff.mp ((rim_norm hr _).trans_ne hr.ne')) ht
  have hp (s t : ℝ) : H (s,t+2*π) = H (s,t) := by
    simp only [H,radial,rim_anti,rim_period]
  have hw : ZeroWind (2*π) (fun t => H (0,t)) := by simpa [H,radial] using hz
  refine not_zero_wind_anti ?_ (homotopy hc' hn hp hw)
  intro t
  simp [H,radial,rim_anti,two_mul,neg_sub]

theorem ball_nhds (hr : 0 < r) (hc : ContinuousOn f (closedBall x r))
    (hi : InjOn f (closedBall x r)) :
    f '' closedBall x r ∈ 𝓝 (f x) := by
  have hcl := ((isCompact_sphere x r).image_of_continuousOn
    (hc.mono sphere_subset_closedBall)).isClosed
  have hm : f x ∈ (f '' sphere x r)ᶜ := by
    rintro ⟨z,hz,he⟩
    have hh := hi (sphere_subset_closedBall hz) (mem_closedBall_self hr.le) he
    rw [mem_sphere,hh,dist_self] at hz
    exact hr.ne hz
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (hcl.isOpen_compl.mem_nhds hm)
  refine Filter.mem_of_superset (ball_mem_nhds (f x) hε) ?_
  intro y hy
  by_contra h
  exact antipodal hr hc hi (displace hr hc hs hy h)

theorem image_nhds {s : Set ℂ} (hs : s ∈ 𝓝 x) (hc : ContinuousOn f s)
    (hi : InjOn f s) : f '' s ∈ 𝓝 (f x) := by
  obtain ⟨R,hR,hsub⟩ := nhds_basis_closedBall.mem_iff.mp hs
  exact Filter.mem_of_superset (ball_nhds hR (hc.mono hsub) (hi.mono hsub)) (image_mono hsub)

theorem complex_open (hf : ∀ x, ∃ s ∈ 𝓝 x, ContinuousOn f s ∧ InjOn f s) :
    IsOpenMap f := by
  intro U hu
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨s,hs,hc,hi⟩ := hf x
  have hin : s ∩ U ∈ 𝓝 x := Filter.inter_mem hs (hu.mem_nhds hx)
  exact Filter.mem_of_superset (image_nhds hin (hc.mono inter_subset_left) (hi.mono inter_subset_left))
    (image_mono inter_subset_right)

theorem equiv_open {X : Type*} [TopologicalSpace X] (e : ℂ ≃ₜ X) {F : X → X}
    (hf : ∀ x, ∃ s ∈ 𝓝 x, ContinuousOn F s ∧ InjOn F s) : IsOpenMap F := by
  let g := e.symm ∘ F ∘ e
  have h : IsOpenMap g := by
    apply complex_open
    intro z
    obtain ⟨s,hs,hc,hi⟩ := hf (e z)
    refine ⟨e ⁻¹' s,e.continuous.continuousAt.preimage_mem_nhds hs,?_,?_⟩
    · exact e.symm.continuous.comp_continuousOn (hc.comp e.continuous.continuousOn
        (mapsTo_preimage _ _))
    intro x hx y hy he
    exact e.injective (hi hx hy (e.symm.injective he))
  have hg : e ∘ g ∘ e.symm = F := by ext x; simp [g]
  rw [← hg]
  exact e.isOpenMap.comp (h.comp e.symm.isOpenMap)

/-- Planar invariance of domain in precisely the local form required for the lift. -/
theorem plane_open {F : ℝ × ℝ → ℝ × ℝ}
    (hf : ∀ x, ∃ s ∈ 𝓝 x, ContinuousOn F s ∧ InjOn F s) : IsOpenMap F :=
  equiv_open Complex.equivRealProdCLM.toHomeomorph hf

theorem open_of_local {F : ℝ × ℝ → ℝ × ℝ}
    (hc : Continuous F) (hi : ∀ x, ∃ s ∈ 𝓝 x, InjOn F s) : IsOpenMap F :=
  plane_open (fun x => by obtain ⟨s,hs,h⟩ := hi x; exact ⟨s,hs,hc.continuousOn,h⟩)

end CriticalAMO.PlaneWind
