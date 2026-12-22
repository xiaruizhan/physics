module

public import AA_ChartSymmetry

/-! # The sign switch when a complementary output is present -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.ChartChoice
open Matrix Filter SmoothCylinder GaussianEnd RealUpper
open Tangent (Mat)
open AntiRigidity (front Top top_exists)
open ChartTransition (Complement Standard inBasis relative relative_neg halfGauge)
open CriticalAMO.Frame (transfer recover)
open FrameSection.Translation (harperMatrix)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' E E' : ℝ} {s s' u t D D' : ℂ}
    {c : Construction h e s k} {d : Construction h e' s' k'}
    {J R X : Mat} {A B V W : ℂ → Mat}

theorem one_real : (1 : Mat).map (starRingEnd ℂ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem Signed.anti_ordinary (a : Signed c d J R) (hh : 0 < h)
    (ha : Complement c.D.F A) (v : AntiSolution h (realTransfer e s k) A E D)
    (hw : d.IsOrdinary W) (p : Standard d.D.F W E' u t X) : (u*t,E') = (0,E) := by
  obtain ⟨U,b⟩ := top_exists ha
  obtain ⟨V,b'⟩ := a.back_top hh hw
  obtain ⟨L,hl,he⟩ := (anti_lift v).unique (R := 1) (a.back_shift (ordinary_lift hw))
    c.N.freq (J := 1) (by simp) one_real (by simp)
    b.analytic b.unit b'.analytic (by
      filter_upwards [b.factor,b'.factor] with t ht ht' z hz
      exact ⟨front c z,ht z hz,by rw [one_mul,mul_one,ht' z hz]⟩)
  let Y (z : ℂ) := back J (d.D.F.lift W) z * X
  have hY (z : ℂ) : (1 : Mat) * Y z = A z * (L*X) := by
    rw [← mul_assoc (A z),← he]
    simp [Y]
  have ho (z : ℂ) : Y (z+1) = Y z * (transfer E' u t (project h z / half h 1))ᵀ := by
    have ho := congrArg (fun T : Mat => J * T) (p.output (z-1/2))
    simpa only [Y,inBasis,back,mul_assoc,add_sub_right_comm,project_sub_half] using ho
  have hu := read_right ha.det hY v.output ho
  have hT : IsUnit (L*X)ᵀ.det := by simp [det_mul,hl,p.inv]
  obtain ⟨hE,hb⟩ := recover (e := E') (s := u) (e' := E) (s' := -1) (t' := 0)
    (positive_parameter p.conjugate) (nonsing_inv_mul _ hT) (mul_nonsing_inv _ hT) (by
      intro ξ hξ
      have hn := mul_ne_zero hξ (half_ne h 1)
      have hq := hu (sheet h (ξ*half h 1) (ξ*half h 1))
      rw [anti_output,raw,shifted_phase,project_sheet c.N.freq hn hn,
        mul_div_cancel_right₀ _ (half_ne h 1)] at hq
      simpa only [transpose_mul,transpose_transpose,Complex.ofReal_zero,mul_zero,
        transfer,LaurentEnd.transfer,ConePairing.laurent,id_eq]
        using congrArg Matrix.transpose hq.symm)
  exact Prod.ext (by simpa using hb) (Complex.ofReal_injective hE)

theorem Signed.negative (a : Signed c d J R) (v : AntiSolution h (realTransfer e' s' k') B E' D') :
    Lift h (realTransfer e s k) (back J B) where
  entire := entire_mul (differentiable_const J)
    ((anti_lift v).entire.comp (show Differentiable ℂ (fun z : ℂ => z-1/2) by fun_prop))
  det z := by simp only [back,det_mul,v.det]
  inv z := by simp only [back,det_mul,v.det]; exact mul_ne_zero a.inv v.det_ne
  real z := by
    rw [back,back,Matrix.map_mul,a.real,← v.real (z-1/2)]
    simp [show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
  input z := by
    have ht : realTransfer e s k z * J = J * -realTransfer e' s' k' (z-1/2) := by
      change edge e s k (phase z) * J = J * -edge e' s' k' (phase (z-1/2))
      rw [phase_sub_half,a.edge_eq,mul_neg]
    rw [back,add_sub_right_comm,v.input,← mul_assoc,← ht,mul_assoc,back]

theorem project_add_half (h : ℝ) (z : ℂ) : project h (z+1/2) = half h 1 * project h z := by
  have he := project_sub_half h (z+1/2)
  rw [add_sub_cancel_right,eq_div_iff (half_ne h 1),mul_comm] at he
  exact he.symm

theorem half_rot (h : ℝ) :
    Tendsto (fun t : ℂ => half h 1 * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have hc : Continuous (fun t : ℂ => half h 1 * t) := by fun_prop
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_ne_zero (half_ne _ _) ht

theorem Signed.anti_factor (a : Signed c d J R) (hh : 0 < h)
    (b : Top c A W) (u : Top d B V) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ z, project h z = t →
      relative A (back J B) (z+1/2) = (W (half h 1*t))⁻¹ *
        (R * GaussianEnd.diag (multiplier h)) * (halfGauge (half h z) * V t) := by
  filter_upwards [(half_rot h).eventually (a.back_front hh),
    (half_rot h).eventually b.factor,u.factor] with t ht hw hv z hz
  have hy : project h (z+1/2) = half h 1*t := by rw [project_add_half,hz]
  have he := ht _ hy
  rw [add_sub_cancel_right] at he
  rw [relative,back,add_sub_cancel_right,hw _ hy,hv z hz,
    show front d z = d.D.F.E z * halfGauge (half h z) from rfl,← mul_assoc J,
    ← mul_assoc J,he,Matrix.mul_inv_rev]
  have hu : IsUnit (front c (z+1/2)).det := by simp [AntiRigidity.front_det]
  simp only [mul_assoc,← mul_assoc (front c (z+1/2))⁻¹ (front c (z+1/2)),
    nonsing_inv_mul _ hu,one_mul]

theorem Signed.anti_impossible (a : Signed c d J R) (hh : 0 < h)
    (ha : Complement c.D.F A) (hb : Complement d.D.F B)
    (v : AntiSolution h (realTransfer e s k) A E D)
    (u : AntiSolution h (realTransfer e' s' k') B E' D') : False := by
  obtain ⟨W,b⟩ := top_exists ha
  obtain ⟨V,b'⟩ := top_exists hb
  let K (t : ℂ) := (W (half h 1*t))⁻¹ * (R * GaussianEnd.diag (multiplier h))
  have hk : AnalyticAt ℂ K 0 := analytic_matrix_mul
    ((ChartTransition.inverse_analytic b.analytic b.unit).comp_of_eq
      (f := fun t => half h 1*t) (by fun_prop) (mul_zero _)) analyticAt_const
  have hv : AnalyticAt ℂ (fun t => V (project h 1*t)) 0 :=
    b'.analytic.comp_of_eq (f := fun t => project h 1*t) (by fun_prop) (mul_zero _)
  let C := relative A (back J B)
  have r := anti_lift v
  have s := a.negative u
  have hc : Differentiable ℂ C := ChartTransition.relative_entire r.entire r.det s.entire
  have hn (z : ℂ) : C (z+h) = -C z :=
    relative_neg r.inv r.input (fun w => by rw [s.input,Pi.neg_apply,neg_neg]) z
  have hr (z : ℂ) : (C (conj z)).map (starRingEnd ℂ) = C z := by
    simpa only [C,compare,relative,one_mul] using r.real_compare s one_real z
  have vanish (i : Fin 2) : C (0+1/2) i 0 = 0 := by
    let g (t : ℂ) := K t i 0 * (-(half h 1)⁻¹ * V (project h 1*t) 0 1) +
      K t i 1 * V t 1 0
    have hg : AnalyticAt ℂ g 0 :=
      ((entry hk i 0).mul (analyticAt_const.mul (entry hv 0 1))).add
        ((entry hk i 1).mul (entry b'.analytic 1 0))
    refine half_zero (f := fun z => C (z+1/2) i 0) c.N.freq
      ((entire_iff.mp hc i 0).comp (show Differentiable ℂ (fun z : ℂ => z+1/2) by fun_prop))
      (fun z => by rw [add_right_comm,hn]; rfl) (fun z => ?_) hg ?_ 0
    · have ht : conj z + 1/2 = conj (z+1/2) := by
        simp [show conj (2 : ℂ) = 2 by rw [← one_add_one_eq_two,map_add,map_one]]
      rw [ht]
      exact congrArg (fun T : Mat => T i 0) (hr _)
    filter_upwards [a.anti_factor hh b b',harper_first b' u] with t ht hp z hz
    unfold C
    rw [ht z hz]
    change (K t * (halfGauge (half h z) * V t)) i 0 = _
    simp [g,halfGauge,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hp]
    rw [← hz,← half_sq]
    have ht := half_ne h z
    field_simp
  have hi : (C (0+1/2)).det ≠ 0 := by
    simp [C,relative,det_mul,r.inv,s.inv]
  exact hi (by rw [det_fin_two,vanish 0,vanish 1]; ring)

end CriticalAMO.Monodromy.ChartChoice
