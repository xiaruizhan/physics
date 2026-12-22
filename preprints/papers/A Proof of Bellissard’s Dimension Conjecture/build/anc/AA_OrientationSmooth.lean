module

public import AA_OrientationSpec
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Smoothness of the oriented readout away from its two singular loci -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise

variable {b : Samples}

@[local fun_prop] private theorem ofReal_ct {x : ℝ} :
    ContDiffAt ℝ 1 Complex.ofReal x := Complex.ofRealCLM.contDiff.contDiffAt

@[local fun_prop] private theorem re_ct {x : ℂ} :
    ContDiffAt ℝ 1 Complex.re x := Complex.reCLM.contDiff.contDiffAt

def Regular (b : Samples) (F : Samples → Mat) := ∀ i j, ContDiffAt ℝ 1 (fun x => F x i j) b

theorem Regular.comm {F G : Samples → Mat} (hf : Regular b F) (hg : Regular b G) :
    Regular b (fun x => bracket (F x) (G x)) := by
  intro i j
  simp only [bracket,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  exact (((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))).sub
    (((hg i 0).mul (hf 0 j)).add ((hg i 1).mul (hf 1 j)))

theorem reg_X (b : Samples) : Regular b X := by
  intro i j
  change ContDiffAt ℝ 1 (fun x : Samples => x.1 i j - x.2.1 i j) b
  fun_prop

theorem reg_C (b : Samples) : Regular b C := by
  intro i j
  change ContDiffAt ℝ 1 (fun x : Samples => x.1 i j + x.2.1 i j) b
  fun_prop

theorem reg_Y (b : Samples) : Regular b Y := by
  intro i j
  change ContDiffAt ℝ 1
    (fun x : Samples => x.2.2 i j + x.2.2 i j - (x.1 i j + x.2.1 i j)) b
  fun_prop

theorem read_smooth (hd : 0 < D b) (hn : 0 < (K b)^2 + (S b)^2) (hk : 0 < 1 + kSq b) :
    ContDiffAt ℝ 1 read b := by
  have hK : ContDiffAt ℝ 1 K b := (re_ct.comp b ((reg_X b).comm (reg_Y b) 0 1)).neg
  have hS : ContDiffAt ℝ 1 S b :=
    re_ct.comp b ((reg_X b).comm ((reg_X b).comm (reg_C b)) 0 1)
  have hE : ContDiffAt ℝ 1 E b := by
    unfold E
    simp only [trace_fin_two]
    fun_prop
  have hk' : ContDiffAt ℝ 1 kSq b := by
    unfold kSq
    simp only [det_fin_two]
    exact ((re_ct.comp b (((reg_Y b 0 0).mul (reg_Y b 1 1)).sub
      ((reg_Y b 0 1).mul (reg_Y b 1 0)))).neg).div_const _
  have hD : ContDiffAt ℝ 1 D b := by unfold D; fun_prop
  have hF : ContDiffAt ℝ 1 factor b := by
    unfold factor
    fun_prop (disch := first | exact (div_pos hd hn).ne' | exact hn.ne')
  unfold read
  fun_prop (disch := positivity)

end CriticalAMO.Orientation
