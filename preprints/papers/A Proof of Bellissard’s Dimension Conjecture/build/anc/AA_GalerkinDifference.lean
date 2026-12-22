module

public import AA_GalerkinExtension
public import AA_AntiDecayForcing
public import AA_ReflectBarrier

/-! # From the strip coercivity bounds to weak holomorphic systems -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Galerkin
open HalfShift AntiDecay MeasureTheory Set
open scoped Real

variable {h τ K t : ℝ} {b E : ℂ → ℂ} {u : Trial}

def op (h : ℝ) (p E : ℂ → ℂ) : Operator where
  toFun := Chart.difference h p E
  map_add' := by
    intro u v
    ext x : 1
    simp only [Chart.difference,Pi.add_apply]
    ring
  map_smul' := by
    intro a u
    ext x : 1
    simp only [RingHom.id_apply,Chart.difference,Pi.smul_apply,smul_eq_mul]
    ring

theorem weighted_lp (hu : u ∈ space h) (ht : |t| ≤ h)
    {q : Data} (hm : Measurable q)
    (hq : ∀ x, ‖q x‖ ≤ K * Real.exp (2*π*|x|)) :
    MemLp (fun x : ℝ => q x * u (pt x t)) 2 := by
  obtain ⟨C,hu⟩ := hu
  have hc := hu.line_continuous (Icc_subset_uIcc (abs_le.mp ht))
  apply (memLp_two_iff_integrable_sq_norm (f := fun x : ℝ => q x * u (pt x t))
    (hm.mul hc.measurable).aestronglyMeasurable).mpr
  apply ((integrable_exp_abs (by positivity : 0 < 2*π)).const_mul ((K*C)^2)).mono'
    ((hm.mul hc.measurable).norm.pow_const 2).aestronglyMeasurable
  apply ae_of_all
  intro x
  have hb : ‖u (pt x t)‖ ≤ C * Real.exp (-(3*π)*|x|) := by
    simpa only [pt_re] using hu.bound (pt x t) (by
      rw [pt_im]; exact Icc_subset_uIcc (abs_le.mp ht))
  rw [Real.norm_of_nonneg (sq_nonneg _),Pi.mul_apply,norm_mul]
  refine (pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hq x) hb (norm_nonneg _) ((norm_nonneg _).trans (hq _))) 2).trans_eq ?_
  rw [show -(2*π)*|x| = (2*π*|x| + -(3*π)*|x|) + (2*π*|x| + -(3*π)*|x|) by ring,
    Real.exp_add,Real.exp_add]
  ring

theorem difference_lp (hh : 0 < h) (ha : CoeffBound τ b E K) (hu : u ∈ space h) :
    MemLp (op h (AntiDecay.shift τ b) (AntiDecay.shift τ E) u) 2 := by
  have hx := weighted_lp hu (t := -h) (by rw [abs_neg,abs_of_pos hh])
    (q := fun _ => 1) (K := 1) measurable_const (fun x => by
      simp only [norm_one,one_mul]; exact Real.one_le_exp (by positivity))
  have hy := weighted_lp hu (abs_of_pos hh).le ha.meas_b ha.line_b
  have hz := weighted_lp hu (t := 0) (by simpa using hh.le) ha.meas_E ha.line_E
  change MemLp (Chart.difference h (AntiDecay.shift τ b) (AntiDecay.shift τ E) u) 2
  simpa only [Pi.sub_def,Pi.add_def,pt_zero,one_mul] using! (hx.add hy).sub hz

theorem quadratic_test {f : Data} (hf : MemLp f 2)
    {G : ℂ → Data} (hg : ∀ z, MemLp (G z) 2)
    (hq : ∀ (z : ℂ) (x : ℝ), G z x = (1-z^2)*G 0 x +
      (z^2+z)/2*G 1 x + (z^2-z)/2*G (-1) x) :
    Differentiable ℂ (fun z => test f (G z)) := by
  have he : (fun z => test f (G z)) = fun z =>
      (1-z^2)*test f (G 0) + (z^2+z)/2*test f (G 1) + (z^2-z)/2*test f (G (-1)) := by
    funext z
    let v (a : ℂ) (x : ℝ) := star (f x) * G a x
    have hi (a b : ℂ) : Integrable (fun x => a * v b x) :=
      (test_integrable hf (hg b)).const_mul _
    have heq (x : ℝ) : star (f x) * G z x =
        (1-z^2)*v 0 x + (z^2+z)/2*v 1 x + (z^2-z)/2*v (-1) x := by
      rw [hq z]
      unfold v
      ring
    change (∫ x, star (f x) * G z x) = _
    simp_rw [heq]
    have hi' : Integrable (fun x => (1-z^2)*v 0 x + (z^2+z)/2*v 1 x) :=
      (hi _ _).add (hi _ _)
    rw [integral_add hi' (hi _ _),integral_add (hi _ _) (hi _ _)]
    simp only [integral_const_mul]
    rfl
  rw [he]
  fun_prop

def harperOp (h τ : ℝ) (z : ℂ) : Operator :=
  op h (fun _ => 1) (Harper.coeff h τ z)

theorem harper_lp (hh : 0 < h) (hu : u ∈ space h) (τ : ℝ) (z : ℂ) :
    MemLp (harperOp h τ z u) 2 :=
  by
    have ha := difference_lp hh (harper_coeff_bound h τ z) hu
    rw [shift_diagonal] at ha
    exact ha

theorem harper_coercive (hh : 0 < h) (hs : h < 1/8) (ht : Side h τ)
    {z : ℂ} (hz : z ∈ Barrier.domain) : Coercive h (1/4) (harperOp h τ z) := by
  refine ⟨hh,by norm_num,fun _ hu => harper_lp hh hu _ _,?_⟩
  rintro u ⟨C,hu⟩
  change 1/4 * cost h u ≤ (test (line u)
    (Chart.difference h (fun _ => 1) (Harper.coeff h τ z) u)).re
  simp only [test,Chart.difference,one_mul,line,LinearMap.coe_mk,AddHom.coe_mk]
  exact Harper.coercive hu (by linarith [Real.pi_pos]) (by linarith)
    (ht.abs_eq hh).le hz

end CriticalAMO.Galerkin
