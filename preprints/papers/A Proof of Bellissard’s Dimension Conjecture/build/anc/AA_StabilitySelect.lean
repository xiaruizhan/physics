module

public import AA_StabilityCompare

/-! # The ordinary locus is open, with uniform estimates in the moving input -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise NNReal

def Actual (h : ℝ) (p : Point) (A : Family) : Prop :=
  ∃ c : Build h p, ∃ W, c.IsOrdinary W ∧ A = c.D.F.lift W

variable {h Y K : ℝ} {p q r : Point} {F : Germ} {A W U V : Family}

theorem Actual.zero (a : Actual h p A) : A 0 = 1 := by
  obtain ⟨_,_,hw,rfl⟩ := a
  exact origin hw

theorem Actual.reference (a : Actual h p A) (hh : 0 < h) (hy : 0 < Y)
    (hd : Gauss.SmallDivisor h) (hp : Valid h Y F p) : Reference h Y (system p) (ends h F p) A := by
  obtain ⟨_,_,hw,rfl⟩ := a
  exact hp.ordinary hh hy hd hw

theorem Actual.shift (a : Actual h p A) (z : ℂ) : A (z+h) = system p z * A z := by
  obtain ⟨c,W,_,rfl⟩ := a
  exact SmoothCylinder.Frame.Ordinary.lifted_shift c.N W z

theorem Actual.det (a : Actual h p A) (z : ℂ) : (A z).det = 1 := by
  obtain ⟨_,_,hw,rfl⟩ := a
  exact hw.lifted_det _

theorem Actual.self (a : Actual h p A) (z : ℂ) : change A A z = 1 :=
  adj_left (a.det _)

theorem Test.center (t : Test h Y F A K q p) (hh : 0 < h) (hy : 0 < Y)
    (hd : Gauss.SmallDivisor h) (ha : Actual h p A) (hv : Actual h q V)
    (hp : Valid h Y F p) (hq : Valid h Y F q) (hdist : K * dist q p < 1) :
    ∀ z ∈ box h Y, ‖change A V z‖ ≤ 1 + ‖(1:Mat)‖ := by
  intro z hz
  have ht := t (hv.reference hh hy hd hq).sol (ha.reference hh hy hd hp).sol (by simp)
    (.inr (hv.zero.trans ha.zero.symm)) (b := ‖(1:Mat)‖) (fun w _ => by rw [ha.self]) z hz
  rw [ha.self] at ht
  have hm : ‖(1:Mat)‖ ≤ 1 := by
    rw [Matrix.norm_le_iff zero_le_one]
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  have ht' := ht.trans ((mul_le_of_le_one_left (norm_nonneg _) hdist.le).trans hm)
  linarith [(abs_le.mp (abs_norm_sub_norm_le (change A V z) (1:Mat))).2]

theorem select {E G : Type*} [Nonempty G] {l : Filter E} {R : E → G → Prop}
    (ha : ∀ᶠ x in l, ∃ y, R x y) : ∃ f : E → G, ∀ᶠ x in l, R x (f x) := by
  classical
  let f := fun x => if h : ∃ y, R x y then Classical.choose h else Classical.arbitrary G
  exact ⟨f,ha.mono fun x h => by rw [show f x = Classical.choose h from dite_eq_left h]; exact h.choose_spec⟩

theorem Actual.open (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∀ᶠ q in 𝓝 p, ∀ c : Build h q, CriticalAMO.Frame.Framed c.D.atlas := by
  obtain ⟨F,Y,hy,hv,he⟩ := common p hh hd
  obtain ⟨K,_,ht⟩ := (a.reference hh hy hd hv.self_of_nhds).test hh hy hv he
  have hc : ContinuousAt (fun q : Point => (q,q)) p := by fun_prop
  filter_upwards [hc.eventually ht,hv] with q hq v c
  exact hq.framed hh hy hd a.det v c

theorem Actual.nearby (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ∃ B : Point → Family, ∀ᶠ q in 𝓝 p, Actual h q (B q) := by
  apply select
  filter_upwards [a.open hh hd] with q hq
  obtain ⟨c⟩ := construct q.phase_unit q.surface hh hd
  obtain ⟨W,hw⟩ := SmoothCylinder.Frame.ordinary_exists
    (F := c.D.F) (r := c.D.δ/2) (R := 2*c.D.δ⁻¹) (hq c)
  exact ⟨_,c,W,hw,rfl⟩

theorem Actual.bound (a : Actual h p A) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    {B : Point → Family} (hb : ∀ᶠ q in 𝓝 p, Actual h q (B q)) :
    ∃ C Y : ℝ, 0 < C ∧ 0 < Y ∧ ∀ᶠ x : Point × Point in 𝓝 (p,p), ∀ z ∈ box h Y,
      ‖change A (B x.1) z - change A (B x.2) z‖ ≤ C*dist x.1 x.2 := by
  obtain ⟨F,Y,hy,hv,he⟩ := common p hh hd
  obtain ⟨K,hK,ht⟩ := (a.reference hh hy hd hv.self_of_nhds).test hh hy hv he
  have hc : ContinuousAt (fun q : Point × Point => (q.2,p)) (p,p) := by fun_prop
  have he' : ContinuousAt (fun q : Point × Point => K*dist q.2 p) (p,p) := by fun_prop
  refine ⟨K*(1+‖(1:Mat)‖),Y,by positivity,hy,?_⟩
  filter_upwards [ht,hc.eventually ht,continuousAt_fst.eventually (hb.and hv),
    continuousAt_snd.eventually (hb.and hv),he'.eventually_lt continuousAt_const
    (show K*dist p p < 1 by simp)] with x t u b c hdist z hz
  have h₁ := u.center hh hy hd a c.1 hv.self_of_nhds c.2 hdist
  rw [mul_right_comm]
  exact t (b.1.reference hh hy hd b.2).sol (c.1.reference hh hy hd c.2).sol
    (by simp) (.inr (b.1.zero.trans c.1.zero.symm)) h₁ z hz


theorem Actual.unique (a : Actual h p A) (b : Actual h p V) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : A = V := by
  obtain ⟨F,Y,hy,hv,he⟩ := common p hh hd
  have ha := a.reference hh hy hd hv.self_of_nhds
  have hb := b.reference hh hy hd hv.self_of_nhds
  obtain ⟨K,hK,ht⟩ := ha.test hh hy hv he
  have hc : A =ᶠ[𝓝 (0:ℂ)] V := by
    filter_upwards [(open_inside _ _).mem_nhds (core_inside hh Y (zero_core hh hy))] with z hz
    have h := ht.self_of_nhds hb.sol ha.sol (by simp) (.inr (b.zero.trans a.zero.symm))
      (b := ‖(1:Mat)‖) (fun w _ => by rw [a.self]) z (inside_box _ _ hz)
    have hl : change A V z = change A A z := by
      apply sub_eq_zero.mp
      exact norm_eq_zero.mp ((h.trans (by simp)).antisymm (norm_nonneg _))
    have h₁ := congrArg (fun X => A z * X) hl
    simpa only [change,← Matrix.mul_assoc,adj_right (a.det _),one_mul] using h₁.symm
  have h₁ : AnalyticOnNhd ℂ A univ := fun _ _ => ha.sol.entire.analyticAt _
  exact h₁.eq_of_eventuallyEq (fun _ _ => hb.sol.entire.analyticAt _) hc

end CriticalAMO.Stability
