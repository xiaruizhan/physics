module

public import AA_WindingParam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuity across the signed Harper line of the finite chart -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet Filter
open scoped Topology

variable {p : P}

theorem angle_range (hp : p ∈ cell) : angle p ∈ Ioo (-(π/2)) (π/2) := by
  by_cases hk : coupling p.2 = 0
  · have hy := (coupling_zero_iff hp.2.1).mp hk
    obtain ⟨hl,hu⟩ := hp.2.2 hy
    simp only [angle,cap,hy,mul_zero,sin_zero,abs_zero,zero_div,arctan_zero,sub_zero]
    constructor <;> linarith [mul_pos hl pi_pos,mul_lt_mul_of_pos_right hu pi_pos]
  have he : cap p.2 < π/2 := by rw [cap_formula hk]; exact arctan_lt_pi_div_two _
  have hc : 0 ≤ cap p.2 := (arctan_nonneg.mpr (by norm_num : (0:ℝ) ≤ 4)).trans (cap_lower _)
  unfold angle
  constructor <;> linarith [mul_nonneg hp.1.1 hc,mul_le_of_le_one_left hc hp.1.2]

theorem energy_cont (hp : p ∈ cell) : ContinuousAt energy p :=
  (continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (angle_range hp))).comp
    continuous_angle.continuousAt

theorem coupling_cont {y : ℝ} (hy : |y| ≤ 1/2) : ContinuousAt coupling y :=
  (continuousOn_tan_Ioo.continuousAt (isOpen_Ioo.mem_nhds (coupling_range hy))).comp
    (f := fun z : ℝ => π*z/2) (by fun_prop)

theorem untwisted_cont (hp : p ∈ cell) : ContinuousAt untwisted p :=
  (Energy.ct_s 1).continuousAt.comp (f := fun q : P => (energy q,coupling q.2))
    ((energy_cont hp).prodMk
    ((coupling_cont hp.2.1).comp continuous_snd.continuousAt))

theorem phase_cont {z : ℝ × P} (hp : z.2 ∈ cell) :
    ContinuousAt (fun w : ℝ × P => phase w.1 w.2) z := by
  refine ((untwisted_cont hp).comp continuous_snd.continuousAt).mul ?_
  simp only [Angle.phase,Circle.coe_exp,twist]
  fun_prop

theorem physical_cont {z : ℝ × P} (hp : z.2 ∈ cell) :
    ContinuousAt (fun w : ℝ × P => physical w.1 w.2) z := by
  have hk : ContinuousAt (fun w : ℝ × P => coupling w.2.2) z :=
    (coupling_cont hp.2.1).comp (f := fun w : ℝ × P => w.2.2) continuous_snd.snd.continuousAt
  by_cases h : coupling z.2.2 = 0
  · refine ((energy_cont hp).comp continuous_snd.continuousAt).congr ?_
    have hy : |z.2.2| < 1/4 := by rw [(coupling_zero_iff hp.2.1).mp h]; norm_num
    filter_upwards [(continuous_snd.snd.abs.tendsto z).eventually_lt_const hy] with w hw
    exact (physical_center hw.le).symm
  have hf : ContinuousAt (fun w : ℝ × P =>
      -(2*(1+(coupling w.2.2)^2)*(phase w.1 w.2).im)/coupling w.2.2) z :=
    ((continuousAt_const.mul (continuousAt_const.add (hk.pow 2))).mul
      (phase_cont hp).im).neg.div hk h
  refine hf.congr ?_
  filter_upwards [hk.eventually_ne h] with w hw
  exact (ite_eq_right hw).symm

theorem chart_cont {z : ℝ × P} (hp : z.2 ∈ cell) :
    ContinuousAt (fun w : ℝ × P =>
      (physical w.1 w.2,phase w.1 w.2,coupling w.2.2)) z :=
  (physical_cont hp).prodMk ((phase_cont hp).prodMk
    ((coupling_cont hp.2.1).comp (f := fun w : ℝ × P => w.2.2) continuous_snd.snd.continuousAt))

end CriticalAMO.Winding
