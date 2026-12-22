module

public import AA_W3Gauge

/-! # Signed projective degree of the real chart transition (W3) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Recip
open Matrix Complex ConePositive RealUpper
open Tangent (Mat)
open scoped Real ComplexConjugate Matrix.Norms.Elementwise

variable {k h e e' : ℝ} {s p u : ℂ}

def index (k : ℝ) : ℤ := if 0 < k then 1 else -1

def ref (k : ℝ) (p : ℂ) := if 0 < k then -I * conj p else -I * p

@[simp] theorem ref_unit (k : ℝ) (hp : ‖p‖ = 1) : ‖ref k p‖ = 1 := by
  unfold ref
  split <;> simp [hp]

theorem ref_ne (k : ℝ) (hp : ‖p‖ = 1) : ref k p ≠ 0 :=
  norm_ne_zero_iff.mp ((ref_unit k hp).trans_ne one_ne_zero)

theorem ref_angle (hk : k ≠ 0) (p : ℂ) :
    (lin (gauge k p) * conj (ref k p)).re =
      (|k| *(1/d (-k⁻¹)+d k)*p.im^2 + (k^2+d k/d (-k⁻¹))*p.re^2)/2 := by
  rcases lt_or_gt_of_ne hk with he|he
  · simp [lin,gauge,ref,abs_of_neg he,not_lt.mpr he.le,mul_re,mul_im,sq]
    ring
  · simp [lin,gauge,ref,abs_of_pos he,he,mul_re,mul_im,sq]
    ring

theorem ref_pos (hk : k ≠ 0) (hp : ‖p‖ = 1) :
    0 < (lin (gauge k p) / ref k p).re := by
  rw [div_eq_mul_inv,← ChartTransition.conj_unit (ref_unit k hp),ref_angle hk]
  have h₁ : 0 < |k| := abs_pos.mpr hk
  have h₂ := d_pos k
  have h₃ := d_pos (-k⁻¹)
  have hp' : p.re ≠ 0 ∨ p.im ≠ 0 := by
    by_contra! ha
    have : p = 0 := Complex.ext ha.1 ha.2
    simp [this] at hp
  rcases hp' with ha|ha <;> positivity

def path (u : ℂ) (x : ℝ) := u * (turn x)⁻¹

theorem path_unit (hu : ‖u‖ = 1) (x : ℝ) : ‖path u x‖ = 1 := by simp [path,hu]

@[fun_prop] theorem path_cont (u : ℂ) : Continuous (path u) :=
  continuous_const.mul ((show Continuous turn by unfold turn; fun_prop).inv₀ turn_ne)

@[simp] theorem path_one (u : ℂ) (x : ℝ) : path u (x+1) = -(path u x) := by
  simp [path,turn_one]

@[simp] theorem ref_neg (k : ℝ) (p : ℂ) : ref k (-p) = -ref k p := by
  unfold ref
  split <;> simp

@[simp] theorem gauge_neg (k : ℝ) (p : ℂ) : gauge k (-p) = -gauge k p := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gauge] <;> ring

@[fun_prop] theorem gauge_cont (k : ℝ) : Continuous (gauge k) := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [gauge] <;> fun_prop

@[fun_prop] theorem ref_cont (k : ℝ) : Continuous (ref k) := by
  unfold ref
  split <;> fun_prop

theorem ref_exp (k : ℝ) (hu : ‖u‖ = 1) (x : ℝ) :
    exp (log (ref k u) + (index k : ℂ) * π*x*I) = ref k (path u x) := by
  rw [exp_add,exp_log (ref_ne k hu)]
  by_cases hk : 0 < k
  · simp [index,ref,hk,path,ChartTransition.conj_unit (turn_unit x),mul_assoc]
    simp [turn,mul_assoc]
  · simp [index,ref,hk,path,mul_assoc,turn,exp_neg]

def logGauge (k : ℝ) (u : ℂ) (x : ℝ) :=
  log (ref k u) + (index k : ℂ) * π*x*I +
    log (lin (gauge k (path u x)) / ref k (path u x))

theorem logGauge_cont (hk : k ≠ 0) (hu : ‖u‖ = 1) : Continuous (logGauge k u) := by
  refine Continuous.add (by fun_prop) ?_
  have hc := (lin_cont.comp ((gauge_cont k).comp (path_cont u))).div
    ((ref_cont k).comp (path_cont u)) (fun x => ref_ne k (path_unit hu x))
  exact hc.clog fun x => mem_slitPlane_iff.mpr (.inl (ref_pos hk (path_unit hu x)))

theorem logGauge_exp (hk : k ≠ 0) (hu : ‖u‖ = 1) (x : ℝ) :
    exp (logGauge k u x) = lin (gauge k (path u x)) := by
  have hp := path_unit hu x
  have hv := ref_ne k hp
  rw [logGauge,exp_add,ref_exp k hu,exp_log (div_ne_zero (gauge_direct hk hp).ne hv),
    mul_div_cancel₀ _ hv]

theorem logGauge_shift (k : ℝ) (u : ℂ) (x : ℝ) :
    (logGauge k u (x+1)).im = (logGauge k u x).im + (index k)*π := by
  rw [logGauge,path_one,ref_neg,gauge_neg,lin_neg,neg_div_neg_eq,logGauge]
  simp [Complex.mul_re,Complex.mul_im]
  ring

theorem change_degree (hk : k ≠ 0) (hs : ‖s‖ = 1) (he : Surface e s k)
    (he' : (e':ℂ) = ChartTransition.nextE (turn h) s (I*k))
    (M N : Loop) (hm : ∀ x : ℝ, (M x).A = realTransfer e s k x)
    (hn : ∀ x : ℝ, (N x).A = realTransfer e' (turn h/s) (-k⁻¹) x) :
    ∃ a : ℤ, N.U h = M.U h + (index k)*π*h + a*π := by
  obtain ⟨u,hu,ha⟩ := choose_phase hk hs (turn_unit h)
  apply degree M N (α:=-(h/2)) ((gauge_cont k).comp (path_cont u))
    (fun x => gauge_direct hk (path_unit hu x)) (logGauge_cont hk hu)
    (logGauge_exp hk hu) (logGauge_shift k u)
  intro x
  left
  rw [hm,hn]
  exact gauge_transfer hk hs he he' ha x

end CriticalAMO.RealWinding.Recip
