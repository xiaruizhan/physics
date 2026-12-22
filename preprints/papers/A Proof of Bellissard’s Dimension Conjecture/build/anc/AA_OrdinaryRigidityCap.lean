module

public import AA_ChartTransitionEnds

/-! # Upper-end comparison for the constructed ordinary chart

All comparisons are in the fixed real bases. A relative right multiplier
X need not be real. The upper estimate will be used for X and for its
entrywise conjugate, whose reflected estimate gives the lower one.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Filter Matrix Metric SmoothCylinder GaussianEnd RealUpper
open Tangent (Mat)
open CriticalAMO.Frame (Cap)
open SmoothCylinder.Frame (norm_project_one)
open SmoothCylinder.Frame.Ordinary (output)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

namespace Construction

variable {h e k : ℝ} {s : ℂ} (c : Construction h e s k)

abbrev IsOrdinary (W : ℂ → Mat) := c.D.F.Ordinary (c.D.δ/2) (2*c.D.δ⁻¹) W

def outer (ξ : ℂ) : Mat := (base k)⁻¹ * c.germ ξ * adjust k

theorem outer_analytic : AnalyticAt ℂ c.outer 0 := by
  have hg : AnalyticAt ℂ c.germ 0 :=
    AnalyticAt.pi (f := fun i z => c.germ z i) fun i =>
      AnalyticAt.pi (f := fun j z => c.germ z i j) (c.germ_spec.analytic i)
  exact analytic_matrix_mul (analytic_matrix_mul analyticAt_const hg) analyticAt_const

theorem outer_det : ∀ᶠ ξ in 𝓝 (0 : ℂ), (c.outer ξ).det = 1 := by
  filter_upwards [c.germ_spec.det] with ξ hξ
  have ha : (adjust k).det = -(base k).det := by simp [adjust,det_fin_two]
  rw [outer,det_mul,det_mul,hξ,ha,det_nonsing_inv,Ring.inverse_eq_inv]
  have := (base_unit k).ne_zero
  field_simp

theorem split_top {z : ℂ} (hz : ‖project h z‖ < c.D.δ) :
    c.D.F.E z = c.outer (phase z) * GaussianEnd.diag (gaussian h z) := by
  have he : GaussianEnd.diag (gaussian h z) * adjust k =
      adjust k * GaussianEnd.diag (gaussian h z) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [GaussianEnd.diag, adjust, Matrix.mul_apply, Fin.sum_univ_two,mul_comm]
  rw [c.D.top z hz, realFrame,GaussianEnd.upper,outer]
  simp only [mul_assoc,he]

end Construction

namespace OrdinaryRigidity

def cmp (A B : ℂ → Mat) (X : Mat) (z : ℂ) := A z * X * (B z)⁻¹

def gauge (a : ℂ) : Fin 2 → ℂ := ![a,a⁻¹]

theorem diagonal_gauge (a : ℂ) : Matrix.diagonal (gauge a) = GaussianEnd.diag a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gauge,GaussianEnd.diag]

theorem inverse_gauge {a : ℂ} (ha : a ≠ 0) :
    (GaussianEnd.diag a)⁻¹ = GaussianEnd.diag a⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [← diag_mul, mul_inv_cancel₀ ha]
  simp [GaussianEnd.diag,one_fin_two]

theorem twist_diag (t : ℂ) : Matrix.diagonal (gauge (-t)) = !![-t,0;0,-1/t] := by
  simp [diagonal_gauge, GaussianEnd.diag,div_eq_mul_inv]

theorem sep {t : ℂ} (ht : t ≠ 0) (hr : ‖t‖ < 1) : ‖gauge (-t) 0‖ < ‖gauge (-t) 1‖ := by
  simp only [gauge,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,
    norm_neg,norm_inv]
  exact hr.trans_le ((one_le_inv₀ (norm_pos_iff.mpr ht)).mpr hr.le)

variable {A B W V : ℂ → Mat} {X : Mat}
  {h e k e' k' : ℝ} {s s' : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'}

theorem cmp_analytic (hc : c.IsOrdinary W) (hd : d.IsOrdinary V) (X : Mat) :
    AnalyticAt ℂ (cmp W V X) 0 :=
  analytic_matrix_mul (analytic_matrix_mul (hc.near_top c.N) analyticAt_const)
    (analytic_inv (hd.near_top d.N) hd.det)

theorem cmp_factor (c : Construction h e s k) (d : Construction h e' s' k')
    (W V : ℂ → Mat) (X : Mat) (z : ℂ)
    (hc : ‖project h z‖ < c.D.δ) (hd : ‖project h z‖ < d.D.δ) :
    cmp (c.D.F.lift W) (d.D.F.lift V) X z =
      c.outer (phase z) * (Matrix.diagonal (gauge (gaussian h z)) * cmp W V X (project h z) *
        Matrix.diagonal (gauge (gaussian h z)⁻¹)) * (d.outer (phase z))⁻¹ := by
  simp only [cmp, SmoothCylinder.Frame.lift, c.split_top hc, d.split_top hd,
    Matrix.mul_inv_rev, inverse_gauge (gaussian_ne h z), diagonal_gauge, mul_assoc]

def Matches (c : Construction h e s k) (d : Construction h e' s' k')
    (W V : ℂ → Mat) (X : Mat) : Prop :=
  ∀ t, t ≠ 0 → output c.D.F W t * X = X * output d.D.F V t

theorem twist_near (hc : c.IsOrdinary W) (hd : d.IsOrdinary V) (hx : Matches c d W V X) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      Matrix.diagonal (gauge (-t)) * cmp W V X (project h 1 * t) =
        cmp W V X t * Matrix.diagonal (gauge (-t)) := by
  filter_upwards [c.N.near_zero,d.N.near_zero,self_mem_nhdsWithin] with t h₁ h₂ ht
  have he := congrArg (fun Y => W t * Y * (V (project h 1 * t))⁻¹) (hx t ht)
  dsimp only [output] at he
  rw [h₁.1,h₂.1] at he
  simp only [← mul_assoc, mul_nonsing_inv _ (by simp [hc.det] : IsUnit (W t).det),
    one_mul] at he
  simp only [mul_assoc, mul_nonsing_inv _ (by simp [hd.det] : IsUnit (V (project h 1*t)).det),
    mul_one] at he
  simpa only [cmp,twist_diag,mul_assoc] using he

private theorem continuous_entry {F : ℂ → Mat} {R : ℝ}
    (ha : ∀ z ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ F z) (i j : Fin 2) :
    ContinuousOn (fun z => F z i j) (closedBall (0 : ℂ) R) := by
  intro z hz
  exact (differentiableAt_pi.mp
    (differentiableAt_pi.mp (ha z hz).differentiableAt i) j).continuousAt.continuousWithinAt

private theorem small_above (hh : 0 < h) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ Y : ℝ in atTop, ∀ z : ℂ, Y ≤ z.im → ‖project h z‖ < r := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp ((Reflected.radius_tendsto hh).eventually_lt_const hr)
  filter_upwards [eventually_ge_atTop Y] with R hR z hz
  rw [Reflected.norm_project]
  exact hY _ (hR.trans hz)

/-- The same compactness argument applies on the ordinary chart
(H = 1) and on the complementary chart (H = half h 1). -/
theorem cap_of_factors (c : Construction h e s k) (d : Construction h e' s' k')
    (hh : 0 < h) {H : ℂ} (hH : ‖H‖ = 1) {a : ℂ → ℂ} (ha : ∀ z, a z ≠ 0)
    {K C : ℂ → Mat} (hk : AnalyticAt ℂ K 0)
    (htwist : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      Matrix.diagonal (gauge (-(t/H))) * K (project h 1 * t) =
        K t * Matrix.diagonal (gauge (-(t/H))))
    (hfactor : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t →
      ‖project h z‖ < c.D.δ → ‖project h z‖ < d.D.δ →
      C z = c.outer (phase z) * (Matrix.diagonal (gauge (a z)) * K t *
        Matrix.diagonal (gauge (a z)⁻¹)) * (d.outer (phase z))⁻¹) :
    ∀ᶠ Y : ℝ in atTop, Nonempty (Cap C {z | Y ≤ z.im}) := by
  have hi := ChartTransition.inverse_analytic d.outer_analytic
    (d.outer_det.self_of_nhds.trans_ne one_ne_zero)
  obtain ⟨R,hR,houter⟩ := nhds_basis_closedBall.eventually_iff.mp
    (c.outer_analytic.eventually_analyticAt.and hi.eventually_analyticAt)
  have hlt : ∀ᶠ t : ℂ in 𝓝 0, ‖t‖ < 1 :=
    continuousAt_id.norm.eventually_lt continuousAt_const (by simp)
  obtain ⟨S,hS,hinner⟩ := nhds_basis_closedBall.eventually_iff.mp
    (hk.eventually_analyticAt.and (hlt.and (eventually_nhdsWithin_iff.mp (htwist.and hfactor))))
  filter_upwards [small_above one_pos hR,small_above hh hS,
    small_above hh c.D.pos,small_above hh d.D.pos] with Y hξ ht h₁ h₂
  refine ⟨⟨phase,project h,c.outer,fun ξ => (d.outer ξ)⁻¹,K,
    fun z => gauge (a z),fun z => gauge (a z)⁻¹,fun t => gauge (-(t/H)),
    project h 1,R,S,norm_project_one h,fun z hz => ?_,fun z hz => (ht z hz).le,
    fun z _ => project_ne h z,continuous_entry (fun _ hz => (houter hz).1),
    continuous_entry (fun _ hz => (houter hz).2),
    continuous_entry (fun _ hz => (hinner hz).1),fun t hn hr => ?_,
    fun t hn hr => ?_,fun z _ => ?_,fun z hz => ?_⟩⟩
  · simpa [project] using (hξ z hz).le
  · apply sep (div_ne_zero hn (norm_ne_zero_iff.mp (hH.trans_ne one_ne_zero)))
    rw [norm_div,hH,div_one]
    exact (hinner (show t ∈ closedBall 0 S by simpa [mem_closedBall])).2.1
  · exact ((hinner (show t ∈ closedBall 0 S by simpa [mem_closedBall])).2.2 hn).1
  · rw [diagonal_gauge,diagonal_gauge,← inverse_gauge (ha z),
      mul_nonsing_inv _ (by rw [det_diag (ha z)]; exact isUnit_one)]
  · have he : project h z ∈ closedBall 0 S := by simpa [mem_closedBall] using (ht z hz).le
    exact ((hinner he).2.2 (project_ne h z)).2 z rfl (h₁ z hz) (h₂ z hz)

/-- The outer factors, the gauge, and the rotating inner factor are all
obtained from the two constructions. Only the relative multiplier is
additional data; it need not be invertible for this estimate. -/
theorem upper_cap (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hx : Matches c d W V X) :
    ∀ᶠ Y : ℝ in atTop, Nonempty
      (Cap (cmp (c.D.F.lift W) (d.D.F.lift V) X) {z | Y ≤ z.im}) := by
  refine cap_of_factors c d hh norm_one (gaussian_ne h) (cmp_analytic hc hd X)
    (by simpa using twist_near hc hd hx) (.of_forall ?_)
  rintro t z rfl
  exact cmp_factor c d W V X z

private theorem conj_diag (x : Fin 2 → ℂ) :
    (Matrix.diagonal x).map (starRingEnd ℂ) = Matrix.diagonal (fun i => conj (x i)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

private theorem conj_one : (1 : Mat).map (starRingEnd ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

/-- No relation between the constants at the two ends is assumed.
Reflecting the functions uses the same auxiliary disk variables, so
even the direction of the rotation can be left unchanged. -/
def mirror_cap {Y : ℝ} (a : Cap A {z | Y ≤ z.im})
    (hb : ∀ z, (A (conj z)).map (starRingEnd ℂ) = B z) :
    Cap B {z | z.im ≤ -Y} where
  x z := a.x (conj z)
  t z := a.t (conj z)
  F w := (a.F w).map (starRingEnd ℂ)
  L w := (a.L w).map (starRingEnd ℂ)
  K w := (a.K w).map (starRingEnd ℂ)
  g z i := conj (a.g (conj z) i)
  gi z i := conj (a.gi (conj z) i)
  d w i := conj (a.d w i)
  ρ := a.ρ
  R := a.R
  S := a.S
  rotation := a.rotation
  xr z hz := a.xr _ (by simpa [le_neg] using hz)
  tr z hz := a.tr _ (by simpa [le_neg] using hz)
  tn z hz := a.tn _ (by simpa [le_neg] using hz)
  contF i j := Complex.continuous_conj.comp_continuousOn (a.contF i j)
  contL i j := Complex.continuous_conj.comp_continuousOn (a.contL i j)
  contK i j := Complex.continuous_conj.comp_continuousOn (a.contK i j)
  sep w hw hr := by simpa using a.sep w hw hr
  twist w hw hr := by
    simpa only [Matrix.map_mul,conj_diag] using
      congrArg (fun P : Mat => P.map (starRingEnd ℂ)) (a.twist w hw hr)
  cancel z hz := by
    simpa only [Matrix.map_mul,conj_diag,conj_one] using
      congrArg (fun P : Mat => P.map (starRingEnd ℂ)) (a.cancel (conj z) (by
        simpa [le_neg] using hz))
  factor z hz := by
    rw [← hb, a.factor (conj z) (by simpa [le_neg] using hz)]
    simp only [Matrix.map_mul,conj_diag]

open CriticalAMO.Frame (Framed VolumeFrame wedge wedge_eq)
open CriticalAMO.Frame.Problem (EndValue)
open SmoothCylinder.Frame (det_col)

/-- The ordinary lift already contains the trivialization; normalize
the two limiting columns at infinity without any further choice. -/
theorem framed {M : ℂ → Mat} {F : SmoothCylinder.Frame h M} {r R : ℝ}
    (p : F.Ordinary r R W) : Framed (F.capped r R) := by
  have ha : VolumeFrame (F.capped r R) := fun t => .of_forall (F.capped_det r R t)
  obtain ⟨u,f,hf,hu,he⟩ := (p.whole 0).finite
  obtain ⟨v,g,hg,hv,hd⟩ := (p.whole 1).finite
  have hw : wedge u v = 1 := by
    rw [← wedge_eq ha (p.whole 0).regular (p.whole 1).regular
      (show EndValue _ u from ⟨f,hf,hu,he⟩) (show EndValue _ v from ⟨g,hg,hv,hd⟩) 0,
      ← det_col,p.det]
  have hp := (p.whole 0).combine (p.whole 1) (v 1) (-u 1)
  have hq := (p.whole 0).combine (p.whole 1) (-v 0) (u 0)
  refine ⟨_,_,hp.regular,hq.regular,?_,?_,?_⟩
  · refine ⟨fun z => v 1 • f z + (-u 1) • g z,
      (hf.const_smul (c := v 1)).add (hg.const_smul (c := -u 1)),?_,?_⟩
    · unfold wedge at hw
      ext i
      fin_cases i <;> simp [hu,hv]
      · linear_combination hw
      · ring
    · filter_upwards [he,hd] with w hw hw'
      rw [hw,hw']
  · refine ⟨fun z => (-v 0) • f z + u 0 • g z,
      (hf.const_smul (c := -v 0)).add (hg.const_smul (c := u 0)),?_,?_⟩
    · unfold wedge at hw
      ext i
      fin_cases i <;> simp [hu,hv]
      · ring
      · linear_combination hw
    · filter_upwards [he,hd] with w hw hw'
      rw [hw,hw']
  · intro z
    have hw' := p.det z
    rw [det_col] at hw'
    simp only [wedge,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hw hw' ⊢
    linear_combination hw + (u 0 * v 1 - u 1 * v 0) * hw'

theorem Matches.conjugate (hx : Matches c d W V X) (hc : c.IsOrdinary W)
    (hd : d.IsOrdinary V) : Matches c d W V (X.map (starRingEnd ℂ)) := by
  intro t ht
  have he := congrArg (fun P : Mat => P.map (starRingEnd ℂ))
    (hx _ (FrameWronskian.reflect_ne ht))
  simpa only [Matrix.map_mul,hc.output_real c.N (framed hc) ht,
    hd.output_real d.N (framed hd) ht] using he

theorem cmp_mirror (hc : c.IsOrdinary W) (hd : d.IsOrdinary V) (X : Mat) (z : ℂ) :
    (cmp (c.D.F.lift W) (d.D.F.lift V) (X.map (starRingEnd ℂ)) (conj z)).map
      (starRingEnd ℂ) = cmp (c.D.F.lift W) (d.D.F.lift V) X z := by
  have hi : ((d.D.F.lift V (conj z))⁻¹).map (starRingEnd ℂ) = (d.D.F.lift V z)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hd.lifted_real d.N (framed hd) z,← Matrix.map_mul,
      nonsing_inv_mul _ (by simp [hd.lifted_det]),conj_one]
  have hX : (X.map (starRingEnd ℂ)).map (starRingEnd ℂ) = X := by
    ext i j
    simp
  rw [cmp,Matrix.map_mul,Matrix.map_mul,hi,hX,hc.lifted_real c.N (framed hc),cmp]

theorem both_caps (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hx : Matches c d W V X) :
    ∃ Y : ℝ, Nonempty (Cap (cmp (c.D.F.lift W) (d.D.F.lift V) X) {z | Y ≤ z.im}) ∧
      Nonempty (Cap (cmp (c.D.F.lift W) (d.D.F.lift V) X) {z | z.im ≤ -Y}) := by
  obtain ⟨Y,hu,⟨hl⟩⟩ := ((upper_cap hh hc hd hx).and
    (upper_cap hh hc hd (hx.conjugate hc hd))).exists
  exact ⟨Y,hu,⟨mirror_cap hl (cmp_mirror hc hd X)⟩⟩

end OrdinaryRigidity
end CriticalAMO.Monodromy
