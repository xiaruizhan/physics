module

public import AA_HarperAnchors

/-! # Analytic functions of polynomial growth on the Harper domain

An entrywise algebra suffices: all products have fixed finite length
at each h. We use adjugates, not analytic inversion off the real line.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.HarperAnchors
open Matrix Barrier
open Tangent (Mat)
open scoped Matrix.Norms.Elementwise

structure Growth (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f domain
  bound : ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → ‖f z‖ ≤ K*(1+‖z‖)^m

namespace Growth

variable {f g : ℂ → ℂ}

theorem const (c : ℂ) : Growth (fun _ => c) :=
  ⟨fun _ _ => analyticAt_const,‖c‖,0,norm_nonneg _,by simp⟩

theorem energy : Growth (fun z => z) := by
  refine ⟨fun _ _ => analyticAt_id,1,1,zero_le_one,fun z _ => ?_⟩
  simp

theorem add (hf : Growth f) (hg : Growth g) : Growth (fun z => f z + g z) := by
  obtain ⟨a,m,ha,hf'⟩ := hf.bound
  obtain ⟨b,n,hb,hg'⟩ := hg.bound
  refine ⟨fun z hz => (hf.analytic z hz).add (hg.analytic z hz),a+b,max m n,
    add_nonneg ha hb,fun z hz => ?_⟩
  have h : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((hf' z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_left _ _)) ha))
    ((hg' z hz).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (le_max_right _ _)) hb)))

theorem neg (hf : Growth f) : Growth (fun z => -f z) := by
  refine ⟨fun z hz => (hf.analytic z hz).neg,?_⟩
  simpa only [norm_neg] using hf.bound

theorem sub (hf : Growth f) (hg : Growth g) : Growth (fun z => f z - g z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Growth f) (hg : Growth g) : Growth (fun z => f z * g z) := by
  obtain ⟨a,m,ha,hf'⟩ := hf.bound
  obtain ⟨b,n,hb,hg'⟩ := hg.bound
  refine ⟨fun z hz => (hf.analytic z hz).mul (hg.analytic z hz),a*b,m+n,
    mul_nonneg ha hb,fun z hz => ?_⟩
  rw [norm_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (hf' z hz) (hg' z hz) (norm_nonneg _) (by positivity)

theorem div_const (hf : Growth f) (c : ℂ) : Growth (fun z => f z / c) := by
  simpa only [div_eq_mul_inv] using hf.mul (const c⁻¹)

end Growth

def Regular (B : ℂ → Mat) : Prop := ∀ i j, Growth (fun z => B z i j)

namespace Regular
variable {B C : ℂ → Mat}

theorem of_bound (ha : AnalyticOnNhd ℂ B domain)
    (hb : ∃ K : ℝ, ∃ m : ℕ, 0 ≤ K ∧ ∀ z : ℂ, 0 ≤ z.re → ‖B z‖ ≤ K*(1+‖z‖)^m) :
    Regular B := by
  obtain ⟨K,m,hK,he⟩ := hb
  intro i j
  refine ⟨fun z hz => ?_,K,m,hK,fun z hz => (Matrix.norm_apply_le_norm (B z)).trans
    (he z hz)⟩
  exact (analyticAt_pi_iff (f := fun j z => B z i j)).mp
    ((analyticAt_pi_iff (f := fun i z => B z i)).mp (ha z hz) i) j

theorem const (M : Mat) : Regular (fun _ => M) := fun i j => Growth.const (M i j)

theorem sub (hb : Regular B) (hc : Regular C) : Regular (fun z => B z - C z) :=
  fun i j => (hb i j).sub (hc i j)

theorem mul (hb : Regular B) (hc : Regular C) : Regular (fun z => B z * C z) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hb i 0).mul (hc 0 j)).add ((hb i 1).mul (hc 1 j))

theorem adjugate (hb : Regular B) : Regular (fun z => (B z).adjugate) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  exacts [hb 1 1,(hb 0 1).neg,(hb 1 0).neg,hb 0 0]

theorem det (hb : Regular B) : Growth (fun z => (B z).det) := by
  simp only [det_fin_two]
  exact ((hb 0 0).mul (hb 1 1)).sub ((hb 0 1).mul (hb 1 0))

end Regular

open GaussianEnd RealUpper SmoothCylinder
open CriticalAMO.Frame (transfer)

def input (z x : ℂ) := (base 0)⁻¹ * transfer x (-1) 0 (phase z) * base 0

theorem input_regular (z : ℂ) : Regular (input z) := by
  refine ((Regular.const _).mul (B := fun _ => (base 0)⁻¹)
    (C := fun x => transfer x (-1) 0 (phase z)) ?_).mul (Regular.const _)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer,Tangent.c0,Tangent.p0,Tangent.q0]
  exacts [(Growth.energy.sub (Growth.const _)).sub (Growth.const _),
    Growth.const _,Growth.const _,Growth.const _]

theorem input_real (z : ℂ) (E : ℝ) : input z E = realTransfer E (-1) 0 z := by
  simp [input,realTransfer,raw,transfer,LaurentEnd.transfer,ConePairing.laurent]

def block (h : ℝ) (z : ℂ) : ℕ → ℂ → Mat
  | 0, _ => 1
  | n+1, x => input (z + n*h) x * block h z n x

theorem block_regular (h : ℝ) (z : ℂ) (n : ℕ) : Regular (block h z n) := by
  induction n with
  | zero => exact Regular.const 1
  | succ n ih => exact (input_regular _).mul ih

theorem block_real {h E : ℝ} (c : Construction h E (-1) 0) (W : ℂ → Mat)
    (z : ℂ) (n : ℕ) :
    block h z n E * c.D.F.lift W z = c.D.F.lift W (z+n*h) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    rw [block,input_real,mul_assoc,ih,Nat.cast_succ,add_mul,one_mul,← add_assoc,
      SmoothCylinder.Frame.Ordinary.lifted_shift c.N]

/-- For the height alone two samples suffice. The common conjugacy
disappears after taking the determinant of their difference. -/
theorem transfer_difference (E s t T U : ℂ) :
    ((transfer E s t T)ᵀ - (transfer E s t U)ᵀ).det =
      t^2 * ((T-U)*(T⁻¹-U⁻¹)) := by
  simp [det_fin_two,transfer,Tangent.c0,Tangent.p0,Tangent.q0]
  ring

theorem difference {M N Y : Mat} {E s t T U : ℂ} (hy : Y.det ≠ 0)
    (hm : M * Y = Y * (transfer E s t T)ᵀ)
    (hn : N * Y = Y * (transfer E s t U)ᵀ) (htu : T ≠ U) :
    -(M-N).det / ((T-U)*(T⁻¹-U⁻¹)) = -(t^2) := by
  have hD : (M-N).det = t^2 * ((T-U)*(T⁻¹-U⁻¹)) := by
    apply mul_right_cancel₀ hy
    rw [← det_mul,sub_mul,hm,hn,← mul_sub,det_mul,transfer_difference,mul_comm]
  rw [hD,neg_div,mul_div_cancel_right₀ _ (mul_ne_zero (sub_ne_zero.mpr htu)
    (sub_ne_zero.mpr (inv_injective.ne htu)))]

end CriticalAMO.Monodromy.HarperAnchors
