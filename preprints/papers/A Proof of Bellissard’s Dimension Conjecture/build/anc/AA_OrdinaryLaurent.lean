module

public import AA_Ordinary
public import AA_RealUpper

/-! # Extracting the three Laurent coefficients in the ordinary chart

Only the germ at the upper end is needed. Reflection determines the
opposite pole and bounds the remainder by its values on the disk.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.SmoothCylinder.Frame.Ordinary
open Filter Matrix FrameSection FrameWronskian
open Tangent (Mat)
open CriticalAMO.Frame (Framed)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

theorem three_terms {f g : ℂ → ℂ} (hf : Hol f) (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ z in 𝓝[≠] (0 : ℂ), -z * f z = g z)
    (hr : ∀ z, z ≠ 0 → conj (f (reflect z)) = f z) (z : ℂ) (hz : z ≠ 0) :
    f z = (f 1 + conj (g 0) + g 0) - z * conj (g 0) - z⁻¹ * g 0 := by
  let F : ℂ → ℂ := fun w => f w + w * conj (g 0) + w⁻¹ * g 0
  let G : ℂ → ℂ := fun w => w * conj (g 0) - dslope g 0 w
  have hF : Hol F := by
    intro w hw
    have := hf w hw
    unfold F
    fun_prop
  have hG : DifferentiableAt ℂ G 0 :=
    (differentiableAt_id.mul_const _).sub (hg.dslope 0).differentiableAt
  have hfg : F =ᶠ[𝓝[≠] 0] G := by
    filter_upwards [he,self_mem_nhdsWithin] with w hw hn
    have hn' : w ≠ 0 := hn
    unfold F G
    rw [dslope_of_ne _ hn',slope_def_field,sub_zero,← hw]
    field_simp
    ring
  have href (w : ℂ) (hw : w ≠ 0) : conj (F (reflect w)) = F w := by
    simp only [F,map_add,map_mul,map_inv₀,hr w hw,starRingEnd_self_apply]
    simp [reflect]
    ring
  have hconst := reflected_const hF hG hfg (fun w hw => by
    rw [← href w (norm_pos_iff.mp (zero_lt_one.trans_le hw)),Complex.norm_conj])
  have hx := (hconst z hz).trans (hconst 1 one_ne_zero).symm
  simp only [F,one_mul,inv_one] at hx
  linear_combination hx

variable {h r R : ℝ} {M W : ℂ → Mat} {F : Frame h M}

def polar (t : ℂ) : Mat := !![t^2,0;0,1]

def leading (h : ℝ) (W : ℂ → Mat) (t : ℂ) :=
  (W t)⁻¹ * polar t * W (project h 1 * t)

def residue (W : ℂ → Mat) := (W 0)⁻¹ * polar 0 * W 0

def center (F : Frame h M) (W : ℂ → Mat) :=
  output F W 1 + (residue W).map (starRingEnd ℂ) + residue W

theorem leading_zero (h : ℝ) (W : ℂ → Mat) : leading h W 0 = residue W := by
  simp [leading,residue]

theorem polar_analytic : AnalyticAt ℂ polar 0 := by
  apply AnalyticAt.pi (f := fun i t => polar t i)
  intro i
  apply AnalyticAt.pi (f := fun j t => polar t i j)
  intro j
  fin_cases i <;> fin_cases j <;> simp [polar] <;> fun_prop

variable (P : F.Ordinary r R W) (N : F.Normalized r R)
include P

theorem residue_trace : (residue W).trace = 1 := by
  rw [residue,trace_mul_cycle, mul_nonsing_inv _ (by simp [P.det]),one_mul]
  simp [polar,trace_fin_two]

theorem residue_det : (residue W).det = 0 := by
  simp [residue,det_mul, P.det, show (polar 0).det = 0 by simp [polar,det_fin_two]]

include N

theorem leading_analytic : AnalyticAt ℂ (leading h W) 0 := by
  have hx := P.near_top N
  exact RealUpper.analytic_matrix_mul
    (RealUpper.analytic_matrix_mul (analytic_inv hx P.det) polar_analytic)
    (hx.comp_of_eq (f := fun t => project h 1 * t) (by fun_prop) (mul_zero _))

omit P in
theorem leading_near (W : ℂ → Mat) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (-t) • output F W t = leading h W t := by
  filter_upwards [N.near_zero,self_mem_nhdsWithin] with t ht hn
  have ht' : t ≠ 0 := hn
  have hx : (-t) • F.L t = polar t := by
    rw [ht.1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [polar,pow_two]
    field_simp
  rw [output,leading,← hx,← smul_mul_assoc,← mul_smul_comm]

theorem center_real (hf : Framed (F.capped r R)) :
    (center F W).map (starRingEnd ℂ) = center F W := by
  have ho : (output F W 1).map (starRingEnd ℂ) = output F W 1 := by
    simpa [reflect] using P.output_real N hf one_ne_zero
  ext i j
  have h : conj (output F W 1 i j) = output F W 1 i j :=
    congrArg (fun A : Mat => A i j) ho
  simp [center,h]
  ring

omit P N in
private theorem entry {V : ℂ → Mat} {x : ℂ} (hv : AnalyticAt ℂ V x)
    (i j : Fin 2) : AnalyticAt ℂ (fun t => V t i j) x :=
  (analyticAt_pi_iff (f := fun j t => V t i j)).mp
    ((analyticAt_pi_iff (f := fun i t => V t i)).mp hv i) j

theorem expansion (hf : Framed (F.capped r R)) (t : ℂ) (ht : t ≠ 0) :
    output F W t = center F W - t • (residue W).map (starRingEnd ℂ) - t⁻¹ • residue W := by
  ext i j
  have ho : Hol (fun t => output F W t i j) :=
    fun t ht => (entry (P.output_regular N ht) i j).differentiableAt
  have he : ∀ᶠ t in 𝓝[≠] (0 : ℂ), -t * output F W t i j = leading h W t i j := by
    filter_upwards [leading_near N W] with t hg
    exact congrArg (fun A : Mat => A i j) hg
  have hr (t : ℂ) (ht : t ≠ 0) : conj (output F W (reflect t) i j) = output F W t i j :=
    congrArg (fun A : Mat => A i j) (P.output_real N hf ht)
  have h := three_terms ho (entry (P.leading_analytic N) i j) he hr t ht
  rw [leading_zero] at h
  exact h

end CriticalAMO.SmoothCylinder.Frame.Ordinary
