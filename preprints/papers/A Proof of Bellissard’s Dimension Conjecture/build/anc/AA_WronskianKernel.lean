module

public import AA_WronskianWeight

/-! # Off-diagonal substitution for two different energies (Q8) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Finset Chambers

variable {C δ d m : ℝ} {x y κ A P R : ℂ}

def kernel (x y : ℂ) := (x+y)/(2*(x-y))

theorem kernel_bound (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hd : 0 < ‖x-y‖) :
    ‖kernel x y‖ ≤ 1 / ‖x-y‖ := by
  rw [kernel,norm_div,norm_mul,Complex.norm_ofNat,div_le_div_iff₀ (by positivity) hd]
  have h₁ := norm_add_le x y
  rw [hx,hy] at h₁
  linarith only [mul_le_mul_of_nonneg_right h₁ hd.le]

def masked (δ d : ℝ) (A R : ℂ) : ℂ := if δ < d then R else A

theorem pointwise (hc : 0 ≤ C) (hδ : 0 < δ) (hd : 0 < d) (hm : 0 ≤ m)
    (hk : ‖κ‖ ≤ 1/d) (hap : ‖A-P‖ ≤ C*d*m) (hrp : ‖R-P‖ ≤ C*δ*m) :
    ‖κ * ((masked δ d A R)^2 - P^2)‖ ≤
      2*C*δ*(m*‖A‖/max δ d) + 3*C^2*δ*m^2 := by
  let X := masked δ d A R
  have hp : ‖X-P‖ ≤ C*min δ d*m := by
    unfold X masked
    split
    · next h => rwa [min_eq_left h.le]
    next h => rwa [min_eq_right (le_of_not_gt h)]
  have hb : ‖P‖ ≤ ‖A‖ + C*d*m := by
    have ht := norm_sub_norm_le P A
    rw [norm_sub_rev] at ht
    linarith
  have hx : ‖X+P‖ ≤ 2*‖A‖ + 3*C*max δ d*m := by
    have ht := norm_sub_norm_le X P
    have h₁ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right δ d) hc) hm
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right δ d) hc) hm
    linarith only [hb,hp,ht,h₁,h₂,norm_add_le X P]
  rw [sq_sub_sq,norm_mul,norm_mul]
  apply (mul_le_mul hk (mul_le_mul hx hp (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq
  rcases le_total δ d with h|h
  · rw [max_eq_right h,min_eq_left h]
    field_simp
  rw [max_eq_left h,min_eq_right h]
  field_simp

variable {ι : Type*} {S : Equiv.Perm ι} {z w : ι → ℂ} {h : ℝ}

theorem Orbit.kernel_invariant (a : Orbit S h z) (b : Orbit S h w) (i j : ι) :
    kernel (z (S i)) (w (S j)) = kernel (z i) (w j) := by
  have hn : root h ≠ 0 := Circle.coe_ne_zero _
  rw [kernel,kernel,a.step,b.step,← mul_add,← mul_sub,mul_left_comm (2:ℂ) (root h),
    mul_div_mul_left _ _ hn]

variable [Fintype ι] {a p b : ι → ι → ℂ}

theorem sum_shift (S : Equiv.Perm ι) (f : ι → ι → ℂ) :
    (∑ i, ∑ j, f (S i) (S j)) = ∑ i, ∑ j, f i j := by
  rw [← Equiv.sum_comp S (fun i => ∑ j, f i j)]
  exact sum_congr rfl fun i _ => Equiv.sum_comp S (f (S i))

theorem sum_masked (hz : Orbit S h z) (hw : Orbit S h w)
    (he : ∀ i j, b i j ^ 2 = a (S i) (S j) ^ 2) (δ : ℝ) :
    (∑ i, ∑ j, kernel (z i) (w j) * ((masked δ (chord z w i j) (a i j) (b i j))^2 -
      p i j ^ 2)) = ∑ i, ∑ j, kernel (z i) (w j) * (a i j ^ 2 - p i j ^ 2) := by
  let f (i j : ι) := if δ < chord z w i j then kernel (z i) (w j) * a i j ^ 2 else 0
  have ht (i j : ι) :
      kernel (z i) (w j) * ((masked δ (chord z w i j) (a i j) (b i j))^2 - p i j ^ 2) =
      kernel (z i) (w j) * (a i j ^ 2 - p i j ^ 2) + (f (S i) (S j) - f i j) := by
    unfold f masked
    rw [hz.kernel_invariant hw,hz.invariant hw]
    split
    · rw [he]; ring
    ring
  simp only [ht,sum_add_distrib,sum_sub_distrib,sum_shift S f,sub_self,add_zero]

variable {u v : ι → ℝ} {K : ℝ} {Q : ℕ}

def kernelCost (C K : ℝ) :=
  2*C*(1/Real.log 2 + logCost C K) + 3*C^2/Real.log 2

theorem Q8 (prof : Profile S h z w (fun i j => ‖a i j‖) u v δ C)
    (ha : Arithmetic h Q K)
    (hz : ∀ i, z i ^ Q = Complex.I) (hw : ∀ i, w i ^ Q = -Complex.I)
    (he : ∀ i j, b i j ^ 2 = a (S i) (S j) ^ 2)
    (hap : ∀ i j, ‖a i j-p i j‖ ≤ C * chord z w i j * (u i * v j))
    (hrp : ∀ i j, ‖b i j-p i j‖ ≤ C * δ * (u i * v j))
    (hδ : 0 < δ) (h₁ : δ ≤ 1) :
    ‖∑ i, ∑ j, kernel (z i) (w j) * (a i j ^ 2 - p i j ^ 2)‖ ≤
      kernelCost C K * δ * Real.log (32/δ) := by
  have hc := prof.nonneg
  have hq := ha.pos
  have hw' := prof.weight ha hz hw (fun _ _ => norm_nonneg _) hδ h₁
  rw [← sum_masked prof.left prof.right he δ]
  calc
    _ ≤ ∑ i, ∑ j, (2*C*δ*(u i*v j*‖a i j‖/max δ (chord z w i j)) +
          3*C^2*δ*(u i*v j)^2) := by
      apply (norm_sum_le _ _).trans
      refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
      have hd := (show 0 < 2/(Q:ℝ) by positivity).trans_le
        (prof.left.separation prof.right hq hz hw i j)
      exact pointwise hc hδ hd (mul_nonneg (prof.up i) (prof.vp j))
        (kernel_bound (prof.left.unit i) (prof.right.unit j) hd) (hap i j) (hrp i j)
    _ = 2*C*δ * weighted (chord z w) (fun i j => ‖a i j‖) u v δ + 3*C^2*δ := by
      simp only [sum_add_distrib,← mul_sum]
      rw [mass prof.mass₁ prof.mass₂,mul_one]
      rfl
    _ ≤ 2*C*δ * (1 + logCost C K * Real.log (32/δ)) + 3*C^2*δ :=
      add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity)) le_rfl
    _ ≤ _ := by
      have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
      have h₃ : Real.log 2 ≤ Real.log (32/δ) :=
        Real.log_le_log (by norm_num) ((le_div_iff₀ hδ).mpr (by linarith))
      have hh := mul_nonneg (show 0 ≤ 2*C + 3*C^2 by positivity) (sub_nonneg.mpr h₃)
      unfold kernelCost
      field_simp
      linarith only [hh]

end CriticalAMO.Wronskian
