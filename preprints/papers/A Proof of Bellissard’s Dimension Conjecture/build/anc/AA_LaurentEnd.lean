module

public import AA_Cohomology
public import AA_ProjectiveGerm
public import AA_PositiveCycle

/-! # The holomorphic upper-end frame of the Laurent family (§13.2)

The first column starts at (t,1) in ker Q and uses the adjugate.
The second starts at (1,0) in im Q and uses the forward matrix.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.LaurentEnd
open Filter Matrix Cohomology MeasureTheory
open Tangent (Mat c0 p0 q0)
open ConePairing (laurent)
open scoped Topology

def transfer (e s t z : ℂ) : Mat := laurent id (c0 e s t) (p0 t) (q0 t) z

def D₀ (e s t z : ℂ) : Mat := q0 t - z • c0 e s t + z^2 • p0 t

variable {e s t z η : ℂ}

@[simp] theorem D₀_zero (e s t : ℂ) : D₀ e s t 0 = q0 t := by simp [D₀]

theorem D₀_eq (hz : z ≠ 0) : D₀ e s t z = (-z) • transfer e s t z := by
  ext i j
  simp only [transfer, D₀, laurent, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.add_apply, smul_eq_mul, id_eq]
  field_simp
  ring

theorem det_D₀ (h : e*s*t + (1-t^2)*(s^2-1) = 0) (hz : z ≠ 0) :
    (D₀ e s t z).det = z^2 := by
  have hd : (transfer e s t z).det = 1 :=
    PositiveCycle.det_laurent (z := id) (a := z) h hz
  rw [D₀_eq hz, det_smul, hd]
  simp

theorem analytic_D₀ (e s t : ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun w => D₀ e s t w i j) 0 := by
  simp only [D₀, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  fun_prop

/-- Coordinate in the chart (u,1), transformed by adj D₀(z). -/
def adjAction (e s t : ℂ) (p : ℂ × ℂ) : ℂ :=
  let D := D₀ e s t p.1
  (D 1 1 * p.2 - D 0 1) / (D 0 0 - D 1 0 * p.2)

/-- Coordinate in the chart (1,v), transformed by D₀(η⁻¹z). -/
def forwardAction (e s t η : ℂ) (p : ℂ × ℂ) : ℂ :=
  let D := D₀ e s t (η⁻¹ * p.1)
  (D 1 0 + D 1 1 * p.2) / (D 0 0 + D 0 1 * p.2)

theorem analytic_adjAction (e s t : ℂ) : AnalyticAt ℂ (adjAction e s t) (0,t) := by
  have ha (i j) : AnalyticAt ℂ (fun p : ℂ × ℂ => D₀ e s t p.1 i j) (0,t) :=
    (analytic_D₀ e s t i j).comp_of_eq (analyticAt_fst (p := ((0 : ℂ),t))) rfl
  exact (((ha 1 1).mul analyticAt_snd).sub (ha 0 1)).div
    ((ha 0 0).sub ((ha 1 0).mul analyticAt_snd)) (by simp [q0])

theorem analytic_forwardAction (e s t η : ℂ) :
    AnalyticAt ℂ (forwardAction e s t η) (0,0) := by
  have ha (i j) : AnalyticAt ℂ (fun p : ℂ × ℂ => D₀ e s t (η⁻¹ * p.1) i j) (0,0) := by
    have hw : AnalyticAt ℂ (fun p : ℂ × ℂ => η⁻¹ * p.1) (0,0) :=
      analyticAt_const.mul analyticAt_fst
    exact (analytic_D₀ e s t i j).comp_of_eq hw (mul_zero _)
  exact ((ha 1 0).add ((ha 1 1).mul analyticAt_snd)).div
    ((ha 0 0).add ((ha 0 1).mul analyticAt_snd)) (by simp [q0])

private theorem tendsto_rot (η : ℂ) :
    Tendsto (fun z : ℂ => η*z) (𝓝 0) (𝓝 0) := by
  simpa using (show ContinuousAt (fun z : ℂ => η*z) 0 by fun_prop).tendsto

/-- Both projective directions, in the order ker Q and im Q. Their equations
are written without division and make sense also at the central fibre. -/
theorem directions (e s t : ℂ) (hη : ‖η‖ = 1) :
    ∃ u v : ℂ → ℂ, AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 ∧ u 0 = t ∧ v 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ),
        let D := D₀ e s t z
        D 0 0 * u z + D 0 1 = (D 1 0 * u z + D 1 1) * u (η*z) ∧
        D 1 0 + D 1 1 * v z = (D 0 0 + D 0 1 * v z) * v (η*z) := by
  have hη₀ := norm_ne_zero_iff.mp (hη.trans_ne one_ne_zero)
  obtain ⟨u, hu, hu₀, hE, -⟩ := ProjectiveGerm.fixed_germ (analytic_adjAction e s t)
    (Eventually.of_forall fun x => by simp [adjAction, q0]) hη
  obtain ⟨v, hv, hv₀, hG, -⟩ := ProjectiveGerm.fixed_germ (analytic_forwardAction e s t η)
    (Eventually.of_forall fun x => by simp [forwardAction, q0])
    (show ‖η⁻¹‖ = 1 by simp [hη])
  refine ⟨u, v, hu, hv, hu₀, hv₀, ?_⟩
  have hu' : ContinuousAt (fun z => u (η*z)) 0 :=
    hu.continuousAt.comp_of_eq (f := fun z => η*z) (by fun_prop) (mul_zero _)
  have hc (i j) := (analytic_D₀ e s t i j).continuousAt
  have hn := ((hc 0 0).sub ((hc 1 0).mul hu')).eventually_ne
    (y := 0) (by simp [q0])
  have hm := ((hc 0 0).add ((hc 0 1).mul hv.continuousAt)).eventually_ne
    (y := 0) (by simp [q0, hv₀])
  filter_upwards [hE, (tendsto_rot η).eventually hG, hn, hm] with z hu' hv' hn hm
  dsimp only [adjAction] at hu'
  simp only [forwardAction, inv_mul_cancel_left₀ hη₀] at hv'
  simp only [Pi.sub_apply, Pi.mul_apply] at hn
  constructor
  · linear_combination (eq_div_iff hn).mp hu'
  · exact ((eq_div_iff hm).mp hv').symm.trans (mul_comm _ _)

/-- Assign the second column its scalar b, and give the first the unique
scalar for which the determinant is −1. -/
def frame (u v b : ℂ) : Mat := !![u/((1-u*v)*b), b; 1/((1-u*v)*b), v*b]

theorem det_frame {u v b : ℂ} (hu : 1-u*v ≠ 0) (hb : b ≠ 0) :
    (frame u v b).det = -1 := by
  simp [frame, det_fin_two]
  field_simp
  ring

theorem map_frame {D : Mat} {u U v V b B : ℂ}
    (hd : D.det = z^2)
    (hu : D 0 0*u + D 0 1 = (D 1 0*u+D 1 1)*U)
    (hv : D 1 0 + D 1 1*v = (D 0 0 + D 0 1*v)*V)
    (hb : B = (D 0 0 + D 0 1*v)*b)
    (hu₀ : 1-u*v ≠ 0) (hU₀ : 1-U*V ≠ 0) (hbn : b ≠ 0) (hBn : B ≠ 0) :
    D * frame u v b = frame U V B * !![z^2,0;0,1] := by
  have hh : (D 1 0*u + D 1 1)*((1-U*V)*B) = z^2*((1-u*v)*b) := by
    rw [hb, ← hd, det_fin_two]
    calc
      _ = ((D 1 0*u + D 1 1)*(D 0 0 + D 0 1*v) -
          (D 0 0*u + D 0 1)*(D 1 0 + D 1 1*v))*b := by rw [hu, hv]; ring
      _ = _ := by ring
  have hf := (div_eq_div_iff (mul_ne_zero hu₀ hbn) (mul_ne_zero hU₀ hBn)).mpr hh
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, frame, -one_div]
  · rw [← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div, hu, mul_comm _ U,
      mul_div_assoc, hf]
    ring
  · rw [hb]; ring
  · rw [← mul_div_assoc, ← mul_div_assoc, mul_one, ← add_div, hf]
    ring
  · rw [hb]
    linear_combination b * hv

theorem unscale (hz : z ≠ 0) {F G : Mat}
    (hf : D₀ e s t z * F = G * !![z^2,0;0,1]) :
    transfer e s t z * F = G * !![-z,0;0,-1/z] := by
  have he : !![z^2,0;0,1] = (-z) • (!![-z,0;0,-1/z] : Mat) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp
  rw [D₀_eq hz, smul_mul_assoc, he, mul_smul_comm] at hf
  exact smul_right_injective _ (neg_ne_zero.mpr hz) hf

theorem analytic_frame {u v b : ℂ → ℂ}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) (hb : AnalyticAt ℂ b 0)
    (hv₀ : v 0 = 0) (hb₀ : b 0 = 1) (i j : Fin 2) :
    AnalyticAt ℂ (fun z => frame (u z) (v z) (b z) i j) 0 := by
  have hd : AnalyticAt ℂ (fun z => (1 - u z*v z)*b z) 0 :=
    (analyticAt_const.sub (hu.mul hv)).mul hb
  have hn : (1 - u 0*v 0)*b 0 ≠ 0 := by simp [hv₀, hb₀]
  fin_cases i <;> fin_cases j <;> simp [frame, -one_div]
  · exact hu.div hd hn
  · exact hb
  · exact analyticAt_const.div hd hn
  · exact hv.mul hb

/-- The normalized upper-end germ in §13.2, prior to the Gaussian factors. -/
structure IsNormalized (e s t η : ℂ) (F : ℂ → Mat) : Prop where
  analytic : ∀ i j, AnalyticAt ℂ (fun z => F z i j) 0
  center : F 0 = !![t,1;1,0]
  det : ∀ᶠ z in 𝓝 (0 : ℂ), (F z).det = -1
  equation : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    transfer e s t z * F z = F (η*z) * !![-z,0;0,-1/z]

/-- The surface relation suffices; no division by t (or s) is needed. -/
theorem normalized_frame {h : ℝ} (hs : Gauss.SmallDivisor h)
    (hM : e*s*t + (1-t^2)*(s^2-1) = 0) :
    ∃ F, IsNormalized e s t (rotation h) F := by
  obtain ⟨u, v, hu, hv, hu₀, hv₀, hd⟩ := directions e s t (norm_rotation h)
  let g := fun z => D₀ e s t z 0 0 + D₀ e s t z 0 1 * v z
  have hg : AnalyticAt ℂ g 0 :=
    (analytic_D₀ e s t 0 0).add ((analytic_D₀ e s t 0 1).mul hv)
  have hg₀ : g 0 = 1 := by simp [g, q0, hv₀]
  obtain ⟨b, hb, -, hb₀, hbn, he⟩ := solve_mul hs hg hg₀
  have hn : ∀ᶠ z in 𝓝 (0 : ℂ), 1 - u z*v z ≠ 0 :=
    (continuousAt_const.sub (hu.continuousAt.mul hv.continuousAt)).eventually_ne
      (by simp [hv₀])
  refine ⟨fun z => frame (u z) (v z) (b z),
    analytic_frame hu hv hb hv₀ hb₀, by simp [frame, hu₀, hv₀, hb₀],
    hn.mono fun z hz => det_frame hz (hbn z), ?_⟩
  have hnear := hd.and (he.and (hn.and ((tendsto_rot (rotation h)).eventually hn)))
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hnear hz
  obtain ⟨⟨hu', hv'⟩, hb', hn, hn'⟩ := hnear
  exact unscale hz (map_frame (det_D₀ hM hz) hu' hv' hb' hn hn' (hbn _) (hbn _))

/-- A single full-measure set works for every tail and all points on
the complex parameter surface, including the locus t = 0. -/
theorem ae_normalized_frame_tails : ∀ᵐ x ∂frequencies, ∀ i : ℕ, ∀ e s t : ℂ,
    e*s*t + (1-t^2)*(s^2-1) = 0 →
    ∃ F, IsNormalized e s t (rotation (Gauss.step^[i] x)) F :=
  Gauss.ae_smallDivisor_tails.mono fun _ hx i _ _ _ => normalized_frame (hx i)

end CriticalAMO.LaurentEnd
