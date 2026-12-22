module

public import AA_ExteriorPath
public import AA_WindowContinuity
public import AA_HarperBarrier

/-! # Selection of the small exterior branch (A6)

No continuously varying frame or phase representative is assumed.
Pointwise graph uniqueness identifies the heights of independently
chosen local outputs, and the Harper estimate fixes the branch.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open WindowAnchors HalfShift.Chart Filter
open Tangent (Mat)
open Complex (I)
open scoped Topology Matrix.Norms.Elementwise

variable {h η : ℝ} {p q v : Point}

def coord (p : Point) := (p.s*(I*p.k),p.e)

def Occurs (h : ℝ) (p q : Point) : Prop :=
  Step h p.matrix q.matrix ∧ ChartGraph h (coord p) (.inl (coord q))

def Local (h : ℝ) (p : Point) : Prop :=
  ∃ S : Set Params, S ∈ 𝓝 p.params ∧ ∃ (K : ℝ) (A P Q : Params → Mat),
    Bound h K S (height P Q) ∧ ∀ v : Point, v.params ∈ S → ∃ q, Output h v A P Q q

theorem graph_sq (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    {x : ℂ × ℝ} (hq : ChartGraph h x (.inl (coord q)))
    (hv : ChartGraph h x (.inl (coord v))) : q.k^2 = v.k^2 := by
  have he := Sum.inl.inj (hq.output_unique hv hh hd)
  have ha : |q.k| = |v.k| := by
    simpa [coord,norm_mul,q.phase_unit,v.phase_unit] using
      congrArg (fun a : ℂ × ℝ => ‖a.1‖) he
  rw [← sq_abs,ha,sq_abs]

theorem Local.occurs (hl : Local h p) (hp : p.k = 0 → p.s = -1) :
    ∃ q, Occurs h p q := by
  obtain ⟨S,hs,_,_,_,_,-,H⟩ := hl
  obtain ⟨q,hq,-,hg,-⟩ := H p (mem_of_mem_nhds hs)
  exact ⟨q,hq,hg hp⟩

theorem continuous_sq {p q : unitInterval → Point}
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hp : Continuous (fun t => (p t).params))
    (hn : ∀ t, (p t).k = 0 → (p t).s = -1)
    (hl : ∀ t, Local h (p t)) (ho : ∀ t, Occurs h (p t) (q t)) :
    Continuous (fun t => (q t).k^2) := by
  rw [continuous_iff_continuousAt]
  intro t
  obtain ⟨S,hs,_,_,P,Q,hb,H⟩ := hl t
  have ht : ContinuousAt ((height P Q) ∘ (fun u => (p u).params)) t :=
    (hb.continuousAt hs).comp (f := fun u => (p u).params) hp.continuousAt
  have hc : ContinuousAt (fun u => (height P Q (p u).params).re) t :=
    Complex.continuous_re.continuousAt.comp ht
  apply hc.congr
  filter_upwards [hp.continuousAt.preimage_mem_nhds hs] with u hu
  obtain ⟨v,-,-,hg,he,-⟩ := H (p u) hu
  rw [he,Complex.ofReal_re]
  exact graph_sq hh hd (hg (hn u)) (ho u).2

theorem harper_le (hh : 0 < h) (hs : h < 1/8) (hd : Gauss.SmallDivisor h)
    {E : ℝ} (he : 0 ≤ E) (ho : Occurs h (harper E) q) : q.k^2 ≤ 1 := by
  obtain ⟨g,_,_,-,-,-,-,hm,hg⟩ := harper_barrier hh hs hd
  obtain ⟨v,-,hv,he'⟩ := hm E (by linarith)
  have hv' : ChartGraph h (coord (harper E)) (.inl (coord v)) := by
    simpa [coord,harper] using hv
  have hu := hg E he
  rw [he',Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hu
  rw [graph_sq hh hd ho.2 hv']
  exact hu.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (div_nonneg (mul_nonneg (mul_nonneg (Real.log_nonneg (by norm_num))
      Barrier.rate_pos.le) (le_min he zero_le_one)) hh.le)))

/-- Any actual output in the common graph is on the small side.
The windows are only needed along a fixed energy level. -/
theorem small_graph (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hs : 4*‖Cohomology.rotation h - 1‖ ≤ η) (hd : Gauss.SmallDivisor h)
    (hh : 0 < h) (hh' : h ≤ 1/32)
    (hl : ∀ v : Point, v.e = p.e → |v.k| ≤ 1 → Local h v)
    (hg : ChartGraph h (coord p) (.inl (coord q))) :
    q.k^2 ≤ Real.exp (-(1/(4*h))) := by
  obtain ⟨v,hv,hv',hE,hk'⟩ := choose_rep hk
  have hloc (t : unitInterval) : Local h (arc v hv t) :=
    hl _ hE (arc_norm hv t)
  choose u hu using fun t => (hloc t).occurs (arc_normal hv t)
  have hc := continuous_sq hh hd (arc_cont hv) (arc_normal hv) hloc hu
  have h₀ : (u 0).k^2 ≤ 1 := by
    have ha := hu 0
    rw [arc_start] at ha
    exact harper_le hh (by linarith) hd
      (by linarith [norm_nonneg (Cohomology.rotation h-1)]) ha
  have h₁ : ChartGraph h (coord p) (.inl (coord (u 1))) := by
    have ha := (hu 1).2
    rw [arc_end hv hv',coord,hk',hE] at ha
    exact ha
  rw [graph_sq hh hd hg h₁]
  exact small_arc hv (hE.symm ▸ he) hs hd hh hh' (fun t => (hu t).1) hc h₀

/-- (A6) from actual (R8) windows on the exterior compact set.
The small-frequency cutoff may depend on η; the exponent does not. -/
theorem from_windows (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      (∀ v : Point, 4 + η ≤ v.e → v.e ≤ 5 → |v.k| ≤ 1 → Local h v) →
      ∀ p : Point, 4 + η ≤ p.e → p.e ≤ 5 → |p.k| ≤ 1 → (p.k = 0 → p.s = -1) →
      ∃ q : Point, Occurs h p q ∧ q.k^2 ≤ Real.exp (-(1/(4*h))) := by
  obtain ⟨δ,hδ,ht⟩ := threshold hη
  refine ⟨δ,hδ,fun h hh hs hd hl p he he' hk hn => ?_⟩
  obtain ⟨ha,hb⟩ := ht h hh hs
  obtain ⟨q,hq⟩ := (hl p he he' hk).occurs hn
  exact ⟨q,hq,small_graph hk he ha hd hh hb
    (fun v hv hkv => hl v (hv.symm ▸ he) (hv.symm ▸ he') hkv) hq.2⟩

end CriticalAMO.Monodromy.Exterior
