module

public import AA_WronskianCross
public import AA_CenterStrip
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! # Compact-chart energy perturbation for the mixed pairing -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge
open Tangent (Jet Mat c0 p0 q0 paramJet gauge)
open Complex (I)
open scoped Matrix.Norms.Elementwise Topology NNReal
open Set

def compete (e k b : ℝ) (H : Mat) : Jet :=
  coeff k • (Energy.chart 1).velocity e k b +
  gauge (c0 e (Energy.phase 1 e k) (I*k)) (p0 (I*k)) (q0 (I*k)) H

namespace Smooth

abbrev Param := ℝ × ℝ × ℝ × Mat × ℂ

def domain (L B : ℝ) : Set Param :=
  Icc (-8) 8 ×ˢ Icc (-(1/8)) (1/8) ×ˢ Icc (-L) L ×ˢ Metric.closedBall 0 B ×ˢ Metric.sphere 0 1

def P (p : Param) := Energy.phase 1 p.1 p.2.1
def K (p : Param) : ℂ := I*p.2.1
def T (p : Param) := p.2.2.2.1
def Z (p : Param) := p.2.2.2.2
def C (p : Param) := c0 p.1 (P p) (K p)
def V (p : Param) := (Energy.chart 1).velocity p.1 p.2.1 p.2.2.1
def G (p : Param) := compete p.1 p.2.1 p.2.2.1 (T p)
def A (p : Param) := inverse Z (C p) (p0 (K p)) (q0 (K p)) p
def O (p : Param) := A p * eval Z (G p) p

variable {p : Param} {L B : ℝ}

@[local fun_prop] private theorem ofReal_ct {x : ℝ} :
    ContDiffAt ℝ 1 Complex.ofReal x := Complex.ofRealCLM.contDiff.contDiffAt

theorem compact (L B : ℝ) : IsCompact (domain L B) := by
  exact isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_sphere _ _))))

theorem hr (hp : p ∈ domain L B) : Energy.r p.1 p.2.1 ^ 2 < 1 :=
  Energy.box_regular (abs_le.mpr hp.1) (abs_le.mpr hp.2.1)

theorem hz (hp : p ∈ domain L B) : Z p ≠ 0 := by
  have hh : ‖Z p‖ = 1 := by simpa only [Z,Metric.mem_sphere,dist_zero_right] using hp.2.2.2.2
  exact norm_ne_zero_iff.mp (by rw [hh]; norm_num)

theorem cdr (p : Param) :
    ContDiffAt ℝ 1 (fun x : Param => Energy.r x.1 x.2.1) p := by
  unfold Energy.r
  fun_prop (disch := positivity)

theorem cdP (hp : p ∈ domain L B) : ContDiffAt ℝ 1 P p := by
  have hh := cdr p
  unfold P Energy.phase
  fun_prop (disch := exact (sub_pos.mpr (hr hp)).ne')

theorem cdDs (hp : p ∈ domain L B) :
    ContDiffAt ℝ 1 (fun x : Param => Energy.ds 1 x.1 x.2.1 x.2.2.1) p := by
  have hh := cdr p
  have hd : ContDiffAt ℝ 1 (fun x : Param => Energy.dr x.1 x.2.1 x.2.2.1) p := by
    unfold Energy.dr
    fun_prop (disch := positivity)
  have hy := sub_pos.mpr (hr hp)
  unfold Energy.ds
  fun_prop (disch := first | exact hy.ne' | positivity)

def Mreg (p : Param) (f : Param → Mat) := ∀ i j, ContDiffAt ℝ 1 (fun x => f x i j) p

namespace Mreg
variable {f g : Param → Mat}

theorem add (hf : Mreg p f) (hg : Mreg p g) : Mreg p (fun x => f x + g x) :=
  fun i j => (hf i j).add (hg i j)

theorem sub (hf : Mreg p f) (hg : Mreg p g) : Mreg p (fun x => f x - g x) :=
  fun i j => (hf i j).sub (hg i j)

theorem smul {u : Param → ℂ} (hf : Mreg p f) (hu : ContDiffAt ℝ 1 u p) :
    Mreg p (fun x => u x • f x) := fun i j => hu.mul (hf i j)

theorem mul (hf : Mreg p f) (hg : Mreg p g) : Mreg p (fun x => f x * g x) := by
  intro i j
  simp only [Matrix.mul_apply,Fin.sum_univ_two]
  exact ((hf i 0).mul (hg 0 j)).add ((hf i 1).mul (hg 1 j))

theorem comm (hf : Mreg p f) (hg : Mreg p g) : Mreg p (fun x => Tangent.comm (f x) (g x)) :=
  (hf.mul hg).sub (hg.mul hf)

theorem full (hf : Mreg p f) : ContDiffAt ℝ 1 f p := by
  change ContDiffAt ℝ 1 (fun x => (f x : Fin 2 → Fin 2 → ℂ)) p
  exact contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hf i j

end Mreg

theorem cdT (p : Param) : Mreg p T := by
  intro i j
  change ContDiffAt ℝ 1 (fun x : Param => x.2.2.2.1 i j) p
  fun_prop

theorem cdC (hp : p ∈ domain L B) : Mreg p C := by
  have hh := cdP hp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [C,c0,K] <;> fun_prop

theorem cdV (hp : p ∈ domain L B) : Mreg p (fun x => (V x).1) := by
  have hh := cdP hp
  have hd := cdDs hp
  intro i j
  fin_cases i <;> fin_cases j <;> simp [V,Chart.velocity,Energy.chart,paramJet] <;>
    unfold P at hh <;> fun_prop

theorem cdCoeff (p : Param) : ContDiffAt ℝ 1 (fun x : Param => coeff x.2.1) p := by
  unfold coeff ConePositive.r
  fun_prop (disch := positivity)

theorem cdP0 (p : Param) : Mreg p (fun x => p0 (K x)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [p0,K] <;> fun_prop

theorem cdQ0 (p : Param) : Mreg p (fun x => q0 (K x)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [q0,K] <;> fun_prop

theorem cdLaurent {D E R : Param → Mat} (hp : p ∈ domain L B)
    (hd : Mreg p D) (he : Mreg p E) (hr : Mreg p R) :
    Mreg p (fun x => ConePairing.laurent Z (D x) (E x) (R x) x) := by
  have h : ContDiffAt ℝ 1 Z p := by unfold Z; fun_prop
  exact (hd.sub (he.smul h)).sub (hr.smul (h.inv (hz hp)))

theorem cdA (hp : p ∈ domain L B) : Mreg p A := by
  have hm : Mreg p (fun _ => 1) := fun _ _ => contDiffAt_const
  have ht : ContDiffAt ℝ 1 (fun x => (C x).trace) p := by
    simp only [trace_fin_two]
    exact (cdC hp 0 0).add (cdC hp 1 1)
  exact cdLaurent hp ((hm.smul ht).sub (cdC hp)) (hm.sub (cdP0 p)) (hm.sub (cdQ0 p))

theorem cdG (hp : p ∈ domain L B) : Mreg p (fun x => eval Z (G x) x) := by
  have hv : Mreg p (fun x => (V x).2.1) := fun _ _ => contDiffAt_const
  have hw : Mreg p (fun x => (V x).2.2) := fun _ _ => contDiffAt_const
  exact cdLaurent hp
    (((cdV hp).smul (cdCoeff p)).add ((cdT p).comm (cdC hp)))
    ((hv.smul (cdCoeff p)).add ((cdT p).comm (cdP0 p)))
    ((hw.smul (cdCoeff p)).add ((cdT p).comm (cdQ0 p)))

theorem smooth (hp : p ∈ domain L B) : ContDiffAt ℝ 1 O p :=
  ((cdA hp).mul (cdG hp)).full

theorem lip (L B : ℝ) : ∃ R, LipschitzOnWith R O (domain L B) := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (compact L B)
  intro x hx
  obtain ⟨R,t,ht,hR⟩ := (smooth hx).exists_lipschitzOnWith
  exact ⟨R,t,mem_nhdsWithin_of_mem_nhds ht,hR⟩

theorem mem {e k b : ℝ} {H : Mat} (he : |e| ≤ 8) (hk : |k| ≤ 1/8) (hb : |b| ≤ L)
    (hh : ‖H‖ ≤ B) (a : Circle) :
    (e,k,b,H,(a:ℂ)) ∈ domain L B := by
  refine ⟨abs_le.mp he,abs_le.mp hk,abs_le.mp hb,?_,?_⟩
  · simpa using hh
  simp

end Smooth

def responseMatrix (e k b : ℝ) (H : Mat) (a : Circle) :=
  N e (Energy.phase 1 e k) k a * eval z (compete e k b H) a

theorem responseMatrix_lip (L B : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {e f k b : ℝ} {H : Mat}, |e| ≤ 8 → |f| ≤ 8 → |k| ≤ 1/8 →
      |b| ≤ L → ‖H‖ ≤ B → ∀ a : Circle,
      ‖responseMatrix e k b H a - responseMatrix f k b H a‖ ≤ R*|e-f| := by
  obtain ⟨R,hR⟩ := Smooth.lip L B
  refine ⟨R,R.coe_nonneg,?_⟩
  intro e f k b H he hf hk hb hh a
  have ht := hR.dist_le_mul _ (Smooth.mem he hk hb hh a) _ (Smooth.mem hf hk hb hh a)
  rw [Prod.dist_eq,dist_self, max_eq_left dist_nonneg, Real.dist_eq,dist_eq_norm] at ht
  exact ht

end CriticalAMO.Wronskian
