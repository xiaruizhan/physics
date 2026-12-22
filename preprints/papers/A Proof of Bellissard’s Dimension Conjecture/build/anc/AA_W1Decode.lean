module

public import AA_WindingSeam
public import AA_PlaneLift
public import AA_AntiDecayChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Inverting W1 on the entire finite signed surface

Use one continuous height in (-1,1).  Unlike the fundamental cell,
this chart includes all finite couplings. The sign of the untwisted
real part chooses the horizontal half; the halves agree modulo 2 on
their common boundary.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind
open Monodromy (Point)
open scoped ComplexConjugate Topology

def height (k : ℝ) := 2 * arctan k / π
def ramp (y : ℝ) := min 1 (max 0 (2*|y|-1/2))
def delta (h y : ℝ) := π*h*ramp y
def u (h : ℝ) (p : Point) := p.s / Angle.phase (delta h (height p.k))
def E (h : ℝ) (p : Point) :=
  if p.k = 0 then p.e else -(2*(1+p.k^2)*(u h p).im) / p.k
def xi (h : ℝ) (p : Point) := (1 - arctan (E h p) / cap (height p.k)) / 2
def signX (h : ℝ) (p : Point) := if 0 ≤ (u h p).re then xi h p else -xi h p
def pos (h : ℝ) (p : Point) : P := (signX h p,height p.k)

variable {h k y : ℝ} {p q : Point}

theorem height_mem (k : ℝ) : height k ∈ Ioo (-1:ℝ) 1 := by
  rw [height,mem_Ioo,lt_div_iff₀ pi_pos,div_lt_iff₀ pi_pos]
  constructor <;> linarith [neg_pi_div_two_lt_arctan k,arctan_lt_pi_div_two k]

theorem height_neg (k : ℝ) : height (-k) = -height k := by simp [height,neg_div]

@[simp] theorem height_zero : height 0 = 0 := by simp [height]

theorem coupling_height (k : ℝ) : coupling (height k) = k := by
  rw [coupling,height,show π*(2*arctan k/π)/2 = arctan k by field_simp,tan_arctan]

theorem height_coupling (hy : |y| ≤ 1/2) : height (coupling y) = y := by
  have hm := coupling_range hy
  rw [height,coupling,arctan_tan hm.1 hm.2]
  field_simp

theorem height_small (hk : |k| ≤ 1) : |height k| ≤ 1/2 := by
  have hm := abs_le.mp hk
  have h₁ := arctan_mono hm.1
  have h₂ := arctan_mono hm.2
  rw [arctan_neg,arctan_one] at h₁
  rw [arctan_one] at h₂
  rw [height, abs_le,le_div_iff₀ pi_pos,div_le_iff₀ pi_pos]
  constructor <;> linarith

theorem delta_cell (hy : |y| ≤ 1/2) : delta h y = twist h y := by
  rw [delta,ramp,min_eq_right (max_le (by norm_num) (by linarith))]
  rfl

theorem delta_center (hy : |y| ≤ 1/4) : delta h y = 0 := by
  rw [delta,ramp,max_eq_left (show 2*|y|-1/2 ≤ 0 by linarith),min_eq_right zero_le_one,mul_zero]

theorem u_unit (h : ℝ) (p : Point) : ‖u h p‖ = 1 := by
  rw [u,norm_div,p.phase_unit,Angle.phase,Circle.norm_coe,one_div,inv_one]

theorem u_center (hy : |height p.k| ≤ 1/4) : u h p = p.s := by
  simp [u,delta_center hy,Angle.phase]

theorem E_center (hy : |height p.k| ≤ 1/4) : E h p = p.e := by
  by_cases hk : p.k = 0
  · simp [E,hk]
  rw [E,ite_eq_right hk,u_center hy,AntiDecay.surface_im p.phase_unit p.surface,
    neg_neg,mul_div_cancel_left₀ _ hk]

theorem E_im (h : ℝ) (p : Point) :
    2*(1+p.k^2)*(u h p).im = -(p.k*E h p) := by
  by_cases hk : p.k = 0
  · have hy : |height p.k| ≤ 1/4 := by simp [hk]
    rw [E_center hy,u_center hy,AntiDecay.surface_im p.phase_unit p.surface]
  rw [E,ite_eq_right hk,mul_div_cancel₀ _ hk,neg_neg]

theorem abs_E (hk : p.k ≠ 0) :
    |E h p| = 2*(|p.k|+|p.k|⁻¹)*|(u h p).im| := by
  rw [E,ite_eq_right hk,abs_div,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*(1+p.k^2)),
    div_eq_iff (abs_ne_zero.mpr hk)]
  rw [mul_right_comm _ |(u h p).im|,mul_assoc 2 (|p.k|+|p.k|⁻¹),add_mul,
    inv_mul_cancel₀ (abs_ne_zero.mpr hk),← sq,sq_abs]
  ring

theorem cap_pos (y : ℝ) : 0 < cap y :=
  (arctan_pos.mpr (by norm_num : (0:ℝ) < 4)).trans_le (cap_lower y)

theorem cap_height (hk : k ≠ 0) :
    cap (height k) = arctan (2*(|k|+|k|⁻¹)) := by
  simpa [coupling_height] using cap_formula (y:=height k) (by rwa [coupling_height])

theorem angle_mem (h : ℝ) (p : Point) :
    |arctan (E h p)| ≤ cap (height p.k) := by
  rw [abs_le]
  by_cases hk : p.k = 0
  · rw [hk,height_zero,show cap 0 = π/2 by simp [cap]]
    exact ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have hu : |(u h p).im| ≤ 1 := (Complex.abs_im_le_norm _).trans_eq (u_unit h p)
  rw [cap_height hk,← arctan_neg,arctan_le_arctan_iff,arctan_le_arctan_iff,← abs_le,abs_E hk]
  exact mul_le_of_le_one_right (by positivity) hu

theorem xi_mem (h : ℝ) (p : Point) : xi h p ∈ Icc (0:ℝ) 1 := by
  have ha := abs_le.mp (angle_mem h p)
  have he := (le_div_iff₀ (cap_pos (height p.k))).mpr (show
    -1*cap (height p.k) ≤ arctan (E h p) by simpa using ha.1)
  have hf := (div_le_iff₀ (cap_pos (height p.k))).mpr (show
    arctan (E h p) ≤ 1*cap (height p.k) by simpa using ha.2)
  unfold xi
  constructor <;> linarith

theorem xi_identity (h : ℝ) (p : Point) :
    (1-2*xi h p)*cap (height p.k) = arctan (E h p) := by
  rw [xi,show (1-2*((1-arctan (E h p)/cap (height p.k))/2)) =
    arctan (E h p)/cap (height p.k) by ring,div_mul_cancel₀ _ (cap_pos _).ne']

theorem xi_abs (h : ℝ) (p : Point) : |signX h p| = xi h p := by
  unfold signX
  split <;> simp [abs_of_nonneg (xi_mem h p).1]

theorem xi_seam_iff :
    (u h p).re = 0 ↔ xi h p = 0 ∨ xi h p = 1 := by
  have hu : (u h p).re ^ 2 + (u h p).im ^ 2 = 1 := by
    rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,u_unit,one_pow]
  have h₁ : (u h p).re = 0 ↔ |(u h p).im| = 1 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    constructor <;> intro he <;> nlinarith
  have h₂ : |arctan (E h p)| = cap (height p.k) ↔ xi h p = 0 ∨ xi h p = 1 := by
    rw [← xi_identity,abs_mul,abs_of_pos (cap_pos _)]
    nth_rw 2 [← one_mul (cap (height p.k))]
    rw [mul_left_inj' (cap_pos _).ne']
    constructor
    · intro he
      rcases eq_or_eq_neg_of_abs_eq he with ha|ha
      · left; linarith
      right; linarith
    rintro (he|he) <;> norm_num [he]
  rw [h₁,← h₂]
  by_cases hk : p.k = 0
  · have he := E_im h p
    rw [hk] at he
    simp at he
    rw [he,hk,height_zero,show cap 0 = π/2 by simp [cap]]
    have ht := abs_lt.mpr (arctan_mem_Ioo (E h p))
    simp [ht.ne]
  rw [cap_height hk]
  have hf : |arctan (E h p)| = arctan |E h p| := by
    rcases le_total 0 (E h p) with he|he
    · rw [abs_of_nonneg he,abs_of_nonneg (arctan_nonneg.mpr he)]
    rw [abs_of_nonpos he,arctan_neg,abs_of_nonpos ((arctan_mono he).trans_eq arctan_zero)]
  rw [hf,arctan_inj,abs_E hk]
  exact (mul_right_inj' (show 2*(|p.k|+|p.k|⁻¹) ≠ 0 by positivity)).symm.trans
    (by rw [mul_one])

@[fun_prop] theorem height_cont : Continuous height := by unfold height; fun_prop

theorem u_cont {X : Type*} [TopologicalSpace X] {w : X → Point} {r : X → ℝ}
    (cs : Continuous fun t => (w t).s) (ck : Continuous fun t => (w t).k)
    (cr : Continuous r) :
    Continuous fun t => u (r t) (w t) := by
  have hd : Continuous fun t => delta (r t) (height (w t).k) := by unfold delta ramp; fun_prop
  exact cs.div (Angle.cp.comp hd) (fun _ => Angle.phase_ne _)

theorem E_cont {X : Type*} [TopologicalSpace X] {w : X → Point} {r : X → ℝ}
    (ce : Continuous fun t => (w t).e) (cs : Continuous fun t => (w t).s)
    (ck : Continuous fun t => (w t).k) (cr : Continuous r) :
    Continuous fun t => E (r t) (w t) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases hk : (w t).k = 0
  · have h₀ : |height (w t).k| < 1/4 := by simp [hk]
    apply ce.continuousAt.congr
    filter_upwards [(height_cont.comp ck).abs.continuousAt.eventually_lt
      (continuousAt_const (y:=1/4)) h₀] with z hz
    exact (E_center (h:=r z) (p:=w z) hz.le).symm
  have hu := (u_cont cs ck cr).im
  have hq : ContinuousAt (fun z => -(2*(1+(w z).k^2)*(u (r z) (w z)).im)/(w z).k) t :=
    ContinuousAt.div ((continuous_const.mul (continuous_const.add (ck.pow 2))).mul hu).neg.continuousAt ck.continuousAt hk
  apply hq.congr
  filter_upwards [ck.continuousAt.eventually_ne hk] with z hz
  exact (ite_eq_right hz).symm

theorem xi_cont {X : Type*} [TopologicalSpace X] {w : X → Point} {r : X → ℝ}
    (ce : Continuous fun t => (w t).e) (cs : Continuous fun t => (w t).s)
    (ck : Continuous fun t => (w t).k) (cr : Continuous r) :
    Continuous fun t => xi (r t) (w t) := by
  have he := E_cont ce cs ck cr
  have hc := continuous_cap.comp (height_cont.comp ck)
  exact (continuous_const.sub ((continuous_arctan.comp he).div hc
    (fun _ => (cap_pos _).ne'))).div_const _

theorem signX_seam (hr : (u h p).re = 0) : wave (xi h p) = wave (-(xi h p)) := by
  rcases xi_seam_iff.mp hr with he|he
  · simp [he]
  exact wave_eq.mpr ⟨1, by norm_num [he]⟩

theorem pos_cont {X : Type*} [TopologicalSpace X] {w : X → Point} {r : X → ℝ}
    (ce : Continuous fun t => (w t).e) (cs : Continuous fun t => (w t).s)
    (ck : Continuous fun t => (w t).k) (cr : Continuous r) :
    Continuous fun t => wrap (pos (r t) (w t)) := by
  have cx := xi_cont ce cs ck cr
  have ux : Continuous fun t => (u (r t) (w t)).re := (u_cont cs ck cr).re
  have hf := (wave_cont.comp cx).if_le (wave_cont.comp cx.neg) continuous_const ux
    (fun _ h => signX_seam h.symm)
  refine (hf.prodMk (wave_cont.comp (height_cont.comp ck))).congr ?_
  intro t
  simp only [Function.comp_apply,wrap,pos,signX,apply_ite wave,Pi.neg_apply]

end CriticalAMO.Winding.Decode
