module

public import AA_CenterResponse
public import AA_Chambers
import Mathlib.Tactic.LinearCombination

/-! # Uniform slope bounds in compact angle and energy charts -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RotationJet
open Complex (I)
open Tangent (Jet paramJet)
open Response Filter Set
open scoped Topology NNReal

variable {x k ε : ℝ}

theorem Angle.scaled (hk : k ≠ 0) (x d : ℝ) :
    (k:ℂ) • (chart.velocity x k d - chart.velocity x k 0) =
      (d:ℂ) • H (energy x k) (phase x) k := by
  rw [velocity_eq hk, velocity_eq hk, H_angle hk _ _ (phase_ne x)]
  simp [smul_comm k d]

namespace Energy

theorem tangent (hε : ε^2 = 1) (hr : r x k ^ 2 < 1) (d : ℝ) :
    (d:ℂ) * phase ε x k * (I*k) - beta x (phase ε x k) k * ds ε x k d +
      ((x:ℂ) * phase ε x k + 2*(I*k)*(1-phase ε x k^2))*I = 0 := by
  let f := fun y : ℝ => x + d*(y-k)
  have hx : f k = x := by simp [f]
  have hf : HasDerivAt f d k := by
    simpa [f] using (((hasDerivAt_id' k).sub_const k).const_mul d).const_add x
  obtain ⟨he, hs⟩ := (regular hε hr).2 f d hx hf
  have ht : HasDerivAt (fun y : ℝ => I*y) I k := by
    simpa using (hasDerivAt_id' k).ofReal_comp.const_mul I
  have ho : ∀ᶠ y in 𝓝 k, r (f y) y ^ 2 < 1 := by
    have hc : ContinuousAt (fun y => r (f y) y ^ 2) k :=
      (ct_r.continuousAt.comp (hf.continuousAt.prodMk_nhds continuousAt_id)).pow 2
    exact hc.eventually (gt_mem_nhds (by simpa only [hx] using hr))
  have hz : ∀ᶠ y in 𝓝 k, (f y:ℂ)*phase ε (f y) y*(I*y)+
      (1-(I*y)^2)*(phase ε (f y) y^2-1) = 0 :=
    ho.mono fun _ h => (surface hε h.le).2
  have h := ((he.mul hs).mul ht).add
    (((ht.pow 2).const_sub 1).mul ((hs.pow 2).sub_const 1))
  have hh := h.unique ((hasDerivAt_const k (0:ℂ)).congr_of_eventuallyEq hz)
  simp only [chart, Pi.mul_apply, Pi.pow_apply, hx] at hh
  unfold beta
  linear_combination hh

theorem scaled (hε : ε^2 = 1) (hr : r x k ^ 2 < 1) (d : ℝ) :
    beta x (phase ε x k) k • ((chart ε).velocity x k d - (chart ε).velocity x k 0) =
      (d:ℂ) • H x (phase ε x k) k := by
  have h : beta x (phase ε x k) k * (ds ε x k d - ds ε x k 0) =
      (d:ℂ) * (phase ε x k * (I*k)) := by
    have h0 := tangent hε hr 0
    rw [Complex.ofReal_zero] at h0
    linear_combination h0 - tangent hε hr d
  simp [Chart.velocity, chart, H, paramJet]
  repeat' first | constructor | linear_combination h | linear_combination -h |
    linear_combination I*k*h | linear_combination -I*k*h
  ext i j <;> fin_cases i <;> fin_cases j <;> rfl

end Energy

variable {K : Set (ℝ × ℝ)}

def Chart.SlopeBound (C : Chart) (K : Set (ℝ × ℝ)) (L : ℝ≥0) : Prop :=
  ∀ {h x k d : ℝ}, (x,k) ∈ K → C.Center h x k d → |d| ≤ L

theorem Chart.slope_bound (C : Chart) (hK : IsCompact K) (b : ℝ × ℝ → ℂ)
    (he : ContinuousOn (fun p => C.energy p.1 p.2) K)
    (hs : ContinuousOn (fun p => C.phase p.1 p.2) K)
    (hv : ContinuousOn (fun p => C.velocity p.1 p.2 0) K)
    (hb : ContinuousOn b K)
    (hvel : ∀ x k, (x,k) ∈ K → ∀ d : ℝ,
      b (x,k) • (C.velocity x k d - C.velocity x k 0) =
        (d:ℂ) • H (C.energy x k) (C.phase x k) k) :
    ∃ L : ℝ≥0, C.SlopeBound K L := by
  let P := K × (Circle × ConeLift.Dir)
  let := isCompact_iff_compactSpace.mp hK
  have hc : Continuous (fun w : P =>
      b w.1.val * pair (C.energy w.1.val.1 w.1.val.2) (C.phase w.1.val.1 w.1.val.2)
        w.1.val.2 (C.velocity w.1.val.1 w.1.val.2 0) w.2) :=
    ((continuousOn_iff_continuous_domRestrict.mp hb).comp continuous_fst).mul
      (ct_pair ((continuousOn_iff_continuous_domRestrict.mp he).comp continuous_fst)
        ((continuousOn_iff_continuous_domRestrict.mp hs).comp continuous_fst)
        (continuous_subtypeVal.snd.comp continuous_fst)
        ((continuousOn_iff_continuous_domRestrict.mp hv).comp continuous_fst) continuous_snd)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨⟨max B 0, le_max_right _ _⟩, ?_⟩
  intro h x k d hx hd
  have hL := Response.slope_bound hd.1.1 hd.1.2 hd.accepted (hvel x k hx d)
    (L := B) (fun p => hB (⟨(x,k), hx⟩,p) (mem_univ _))
  exact le_trans (by linarith [abs_nonneg d] : |d| ≤ B) (le_max_left _ _)

theorem Angle.slope_bound (hK : IsCompact K) (hn : ∀ p ∈ K, p.2 ≠ 0) :
    ∃ L : ℝ≥0, chart.SlopeBound K L := by
  refine chart.slope_bound hK (fun p => p.2) ?_ ?_ ?_ ?_ (fun x k hm => scaled (hn _ hm) x)
  · exact fun p hp => (ce (hn p hp) p.1).continuousWithinAt
  · exact (cp.comp continuous_fst).continuousOn
  · intro p hp
    have ht : ContinuousAt (fun q : ℝ × ℝ => (q.1,q.2,(0:ℝ))) p := by fun_prop
    exact ((velocity_cont (hn p hp) p.1 0).comp (f := fun q : ℝ × ℝ =>
      (q.1,q.2,(0:ℝ))) ht).continuousWithinAt
  · fun_prop

namespace Energy

private theorem ct_v (ε : ℝ) (p : ℝ × ℝ) (hr : r p.1 p.2 ^ 2 < 1) :
    ContinuousAt (fun q : ℝ × ℝ => (chart ε).velocity q.1 q.2 0) p := by
  have hd : Continuous (fun q : ℝ × ℝ => dr q.1 q.2 0) :=
    ct_dr.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hr' := ct_r
  have hds : ContinuousAt (fun q : ℝ × ℝ => ds ε q.1 q.2 0) p := by
    unfold ds
    fun_prop (disch := exact mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hr)).ne')
  have hS := (ct_s ε).continuousAt (x := p)
  have ht : ContinuousAt (fun q : ℝ × ℝ => I*q.2) p := by fun_prop
  have hv := ct_jet.continuousAt.comp (hS.prodMk
    (ht.prodMk ((continuousAt_const (y := (0:ℂ))).prodMk hds)))
  simpa only [Function.comp_def, Chart.velocity, chart, Complex.ofReal_zero] using hv

theorem slope_bound (hK : IsCompact K) (hε : ε^2 = 1)
    (hr : ∀ p ∈ K, r p.1 p.2 ^ 2 < 1) :
    ∃ L : ℝ≥0, (chart ε).SlopeBound K L := by
  refine (chart ε).slope_bound hK (fun p => beta p.1 (phase ε p.1 p.2) p.2)
    continuous_fst.continuousOn (ct_s ε).continuousOn
    (fun p hp => (ct_v ε p (hr p hp)).continuousWithinAt) ?_ (fun _ _ hm => scaled hε (hr _ hm))
  have hs := ct_s ε
  unfold beta
  fun_prop

end Energy

namespace Chart
open Chambers Periodic ConeBridge

variable {C : Chart} {g : ℝ → ℝ} {a b r : ℝ} {q : ℕ} {L : ℝ≥0}

theorem SlopeBound.lip (hL : C.SlopeBound K L)
    (hc : ContinuousOn g (uIcc a b)) (hd : DifferentiableOn ℝ g (uIoo a b))
    (hm : ∀ y ∈ uIoo a b, (g y, y) ∈ K)
    (ht : ∀ y ∈ uIoo a b, C.Center r (g y) y (deriv g y)) :
    LipschitzOnWith L g (uIcc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  have hi (x y : ℝ) (hx : x ∈ uIcc a b) (hy : y ∈ uIcc a b) (h : x < y) :
      dist (g y) (g x) ≤ L * dist y x := by
    have hsub : Ioo x y ⊆ uIoo a b := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope' g h (hc.mono (Icc_subset_Icc hx.1 hy.2))
      (hd.mono hsub)
    have hb := hL (hm z (hsub hz)) (ht z (hsub hz))
    rw [he, slope_def_field, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))] at hb
    rwa [Real.dist_eq, Real.dist_eq]
  intro x hx y hy
  rcases lt_trichotomy x y with h|h|h
  · rw [dist_comm, dist_comm x y]
    exact hi _ _ hx hy h
  · simp [h]
  · exact hi _ _ hy hx h

theorem center_of_local {y d : ℝ} (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hd : HasDerivAt g d y) (hr : C.Regular (g y) y)
    (hz : ∀ᶠ t in 𝓝 y, center (root r) q (C.energy (g t) t) (C.phase (g t) t) (I*t) = 0) :
    C.Center r (g y) y d := by
  let p := phases r (centerPhase q)
  obtain ⟨hp, hs, hper⟩ := phases_cycle hη (centerPhase q)
  obtain ⟨he, hδ⟩ := hr.2 g d rfl hd
  have ht : HasDerivAt (fun v : ℝ => I*v) I y := by
    simpa using ((hasDerivAt_id' y).ofReal_comp.const_mul I)
  have hinv (i : ℕ) (_ : i < q) :
      N (C.energy (g y) y) (C.phase (g y) y) y (p i) *
      F (C.energy (g y) y) (C.phase (g y) y) y (p i) = 1 :=
    (inverse_products (z := z) (x := p i) hr.1.2 (Circle.coe_ne_zero _)).1
  obtain ⟨D,E,V,hc,hv⟩ := exists_laurent_cycle (z := z) (x := p)
    (G := N (C.energy (g y) y) (C.phase (g y) y) y) he hδ ht hinv
    (hz.mono fun t h => (trace_center hq hη _ _ _).trans h)
  exact ⟨hr.1, q, p, D, E, V, hq, hp, hs, hper, hc, hv⟩

/-- A common Lipschitz constant is a conclusion, not an input, for
all periodic center graphs in the chart. Endpoints need only continuity. -/
theorem SlopeBound.traceGraph (hL : C.SlopeBound K L)
    (hq : 0 < q) (hη : IsPrimitiveRoot (root r) q)
    (hc : ContinuousOn g (uIcc a b)) (hd : DifferentiableOn ℝ g (uIoo a b))
    (hm : ∀ y ∈ uIoo a b, (g y, y) ∈ K)
    (hr : ∀ y ∈ uIoo a b, C.Regular (g y) y)
    (hz : ∀ y ∈ uIoo a b, center (root r) q (C.energy (g y) y) (C.phase (g y) y) (I*y) = 0) :
    C.TraceGraph L r g a b := by
  refine traceGraph_of_center hq hη (hL.lip (r := r) hc hd hm ?_) hd hr hz
  intro y hy
  have hop : uIoo a b ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
  exact center_of_local hq hη ((hd y hy).differentiableAt hop).hasDerivAt
    (hr y hy) (Filter.eventually_of_mem hop hz)

end Chart
end CriticalAMO.RotationJet
