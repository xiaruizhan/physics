module

public import AA_MonodromyCharts
public import AA_NormalForm

/-! # The overlap of the ordinary and antiperiodic charts (U43–U46)

All half-powers are evaluated on the logarithmic cover.  A constant
change of basis after U45 is kept explicit, so that the new right
multiplier is exactly a transposed standard Laurent matrix.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ChartTransition
open Matrix Tangent SmoothCylinder
open CriticalAMO.Frame (transfer readout)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {e s t H τ b : ℂ} {h : ℝ}

def energy (s t : ℂ) := (t-t⁻¹)*(s-s⁻¹)
def nextS (H s : ℂ) := -H/s
def nextT (t : ℂ) := -t⁻¹
def nextE (H s t : ℂ) := (t-t⁻¹)*(s/H-H/s)

theorem surface_iff (hs : s ≠ 0) (ht : t ≠ 0) :
    e*s*t + (1-t^2)*(s^2-1) = 0 ↔ e = energy s t := by
  unfold energy
  constructor
  · intro he
    field_simp
    linear_combination he
  · rintro rfl
    field_simp
    ring

theorem next_energy (H s t : ℂ) : nextE H s t = energy (nextS H s) (nextT t) := by
  simp [nextE,energy,nextS,nextT,div_eq_mul_inv]
  ring

theorem next_parameter (H s t : ℂ) : nextS H s * nextT t = H/(s*t) := by
  simp [nextS,nextT,div_eq_mul_inv,mul_assoc,mul_comm]

theorem next_trace (t : ℂ) :
    (p0 (nextT t) * q0 (nextT t)).trace = 1-(t⁻¹)^2 := by
  rw [(readout 0 0 _).2.1,nextT,neg_sq]

def L (t τ : ℂ) : Mat := !![0,-t*τ;τ⁻¹,τ]

/-- Constant column transformation taking the two kernel columns to
the standard form of the new right transfer. -/
def J (H s t : ℂ) : Mat := !![1,-t;0,-s/H^2]

def D (H s t τ : ℂ) : Mat := L t τ * J H s t

theorem det_L (t : ℂ) (hτ : τ ≠ 0) : (L t τ).det = t := by
  simp [L,det_fin_two,hτ]

theorem det_J (H s t : ℂ) : (J H s t).det = -s/H^2 := by
  simp [J,det_fin_two]

theorem det_D (H s t : ℂ) (hτ : τ ≠ 0) : (D H s t τ).det = t * (-s/H^2) := by
  rw [D,det_mul,det_L t hτ,det_J]

theorem D_neg (H s t τ : ℂ) : D H s t (-τ) = -D H s t τ := by
  have he : L t (-τ) = -L t τ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [L]
  rw [D,he,neg_mul,D]

theorem D_explicit (H s t τ : ℂ) :
    D H s t τ = !![0,t*s*τ/H^2;τ⁻¹,-t*τ⁻¹-s*τ/H^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D,L,J,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem intertwine (hH : H ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hτ : τ ≠ 0)
    (he : e*s*t + (1-t^2)*(s^2-1) = 0) :
    (transfer e s t (τ^2))ᵀ * D H s t (H*τ) =
      D H s t τ * (transfer (nextE H s t) (nextS H s) (nextT t) (τ^2/H))ᵀ := by
  rw [(surface_iff hs ht).mp he,D_explicit,D_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer,c0,p0,q0,nextE,nextS,nextT,energy,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- The unnormalized chart relation U45, with the change J exhibited. -/
theorem overlap (hH : H ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hτ : τ ≠ 0)
    (he : e*s*t + (1-t^2)*(s^2-1) = 0) :
    (L t τ)⁻¹ * (transfer e s t (τ^2))ᵀ * L t (H*τ) * J H s t =
      J H s t * (transfer (nextE H s t) (nextS H s) (nextT t) (τ^2/H))ᵀ := by
  have hu : IsUnit (L t τ).det := by rw [det_L t hτ]; exact isUnit_iff_ne_zero.mpr ht
  have hx := intertwine hH hs ht hτ he
  unfold D at hx
  rw [mul_assoc,mul_assoc,hx,← mul_assoc,← mul_assoc,nonsing_inv_mul _ hu,one_mul]

def surface (p : ℂ × ℝ) : Prop := ‖p.1‖^2 * p.2 = 2*(1+‖p.1‖^2)*p.1.re

def ordinate (b : ℂ) : ℝ := 2*(b + b⁻¹).re

theorem surface_iff_ordinate {E : ℝ} (hb : b ≠ 0) :
    surface (b,E) ↔ E = ordinate b := by
  have hn := norm_ne_zero_iff.mpr hb
  simp only [surface,ordinate,Complex.add_re,Complex.inv_re,← Complex.sq_norm]
  constructor
  · intro he
    field_simp
    linear_combination he
  · intro he
    rw [he]
    field_simp
    ring

theorem conj_unit (hs : ‖s‖ = 1) : conj s = s⁻¹ := by
  have hn := norm_ne_zero_iff.mp (hs.trans_ne one_ne_zero)
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj',hs,mul_inv_cancel₀ hn]
  simp

theorem ordinate_eq_energy (hs : ‖s‖ = 1) (ht : conj t = -t) :
    (ordinate (s*t) : ℂ) = energy s t := by
  rw [ordinate,← Complex.add_conj,map_add,map_inv₀,map_mul,conj_unit hs,ht]
  simp only [energy,_root_.mul_inv_rev,inv_neg,inv_inv]
  ring

theorem next_ordinate (hH : ‖H‖ = 1) (hs : ‖s‖ = 1) (ht : conj t = -t) :
    (ordinate (H/(s*t)) : ℂ) = nextE H s t := by
  rw [← next_parameter,next_energy]
  apply ordinate_eq_energy
  · simp [nextS,hH,hs]
  · simp [nextT,ht]

def change (H : ℂ) (p : ℂ × ℝ) : ℂ × ℝ := (H/p.1,ordinate (H/p.1))

theorem change_surface (hH : H ≠ 0) {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    surface (change H p) := (surface_iff_ordinate (div_ne_zero hH hp)).mpr rfl

theorem change_involutive (hH : H ≠ 0) {p : ℂ × ℝ} (hp : p.1 ≠ 0) (hs : surface p) :
    change H (change H p) = p := by
  have hi : H / (H/p.1) = p.1 := by field_simp
  have he : p.2 = ordinate p.1 := (surface_iff_ordinate hp).mp hs
  simp only [change,hi,← he]

theorem analytic_ordinate (hb : b ≠ 0) : AnalyticAt ℝ ordinate b := by
  have hg : AnalyticAt ℝ (fun w : ℂ => w+w⁻¹) b :=
    analyticAt_id.add (analyticAt_id.inv hb)
  exact analyticAt_const.mul ((Complex.reCLM.analyticAt _).fun_comp hg)

theorem analytic_change (hH : H ≠ 0) {p : ℂ × ℝ} (hp : p.1 ≠ 0) :
    AnalyticAt ℝ (change H) p := by
  have ha : AnalyticAt ℝ (fun q : ℂ × ℝ => H/q.1) p :=
    analyticAt_const.div analyticAt_fst hp
  exact ha.prod ((analytic_ordinate (div_ne_zero hH hp)).fun_comp
    (f := fun q : ℂ × ℝ => H/q.1) ha)

/-- The overlap graph has no extra limit pairs on either Harper line. -/
theorem overlap_closed (H : ℂ) :
    IsClosed {p : (ℂ × ℝ) × (ℂ × ℝ) |
      surface p.1 ∧ surface p.2 ∧ p.1.1 * p.2.1 = H} := by
  simp only [Set.ofPred_and,surface]
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  apply IsClosed.inter
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  exact isClosed_eq (by fun_prop) continuous_const

theorem overlap_graph (hH : H ≠ 0) (p q : ℂ × ℝ) (hq : surface q) :
    p.1*q.1 = H ↔ p.1 ≠ 0 ∧ change H p = q := by
  constructor
  · intro he
    have hp : p.1 ≠ 0 := left_ne_zero_of_mul (he.trans_ne hH)
    have hn : q.1 ≠ 0 := right_ne_zero_of_mul (he.trans_ne hH)
    have hi : H/p.1 = q.1 := (div_eq_iff hp).mpr ((mul_comm _ _).trans he).symm
    exact ⟨hp,by simp only [change,hi,← (surface_iff_ordinate hn).mp hq]⟩
  · rintro ⟨hp,rfl⟩
    exact mul_div_cancel₀ H hp

def halfGauge (τ : ℂ) : Mat := !![τ⁻¹,0;0,τ]

theorem gauge_unit (hH : H ≠ 0) (hτ : τ ≠ 0) :
    !![-τ^2,0;0,-1/τ^2] * halfGauge (H*τ) =
      halfGauge τ * !![-(τ^2/H),0;0,-1/(τ^2/H)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfGauge,Matrix.mul_apply,Fin.sum_univ_two]
    <;> field_simp

variable {M B U : ℂ → Mat} {z : ℂ}

theorem gauge_end (hh : h ≠ 0) (hu : U (z+h) = M z * U z)
    (hv : U (z+1) = U z * !![-project h z,0;0,-1/project h z]) :
    let V := fun w => U w * halfGauge (half h w)
    V (z+h) = -M z * V z ∧
    V (z+1) = V z * !![-(project h z/half h 1),0;0,-1/(project h z/half h 1)] := by
  have hg : halfGauge (-half h z) = -halfGauge (half h z) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [halfGauge]
  simp only [hu,hv,half_shift hh,hg,half_unit,← half_sq,mul_assoc,mul_neg,neg_mul,
    gauge_unit (half_ne _ _) (half_ne _ _),and_self]

def switch (h : ℝ) (s t : ℂ) (B : ℂ → Mat) (z : ℂ) :=
  B z * D (half h 1) s t (half h z)

theorem switch_input (hh : h ≠ 0) (hi : B (z+h) = M z * B z) :
    switch h s t B (z+h) = -M z * switch h s t B z := by
  simp only [switch,hi,half_shift hh,D_neg,mul_neg,neg_mul,mul_assoc]

theorem switch_output (hs : s ≠ 0) (ht : t ≠ 0)
    (he : e*s*t + (1-t^2)*(s^2-1) = 0)
    (ho : B (z+1) = B z * (transfer e s t (project h z))ᵀ) :
    let H := half h 1
    switch h s t B (z+1) = switch h s t B z *
      (transfer (nextE H s t) (nextS H s) (nextT t) (project h z/H))ᵀ := by
  dsimp only [switch]
  rw [ho,half_unit,← half_sq,mul_assoc,intertwine (half_ne _ _) hs ht (half_ne _ _) he,mul_assoc]

theorem switch_det (hs : s ≠ 0) (ht : t ≠ 0) (hb : (B z).det ≠ 0) :
    (switch h s t B z).det ≠ 0 := by
  rw [switch,det_mul,det_D _ _ _ (half_ne _ _)]
  exact mul_ne_zero hb (mul_ne_zero ht
    (div_ne_zero (neg_ne_zero.mpr hs) (pow_ne_zero 2 (half_ne h 1))))

theorem switch_entire (h : ℝ) (s t : ℂ) (hb : Differentiable ℂ B) :
    Differentiable ℂ (switch h s t B) := by
  apply entire_mul hb
  apply entire_mul _ (differentiable_const _)
  have hg : Differentiable ℂ (half h) := fun z => (half_analytic h z).differentiableAt
  have hi : Differentiable ℂ (fun z => (half h z)⁻¹) :=
    fun z => (hg z).inv (half_ne h z)
  apply entire_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [L] <;> fun_prop

end CriticalAMO.ChartTransition
