module

public import AA_DCap

/-! # Comparison of ordinary frames under the D change -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.DGauge
open Matrix SmoothCylinder RealUpper RealWinding.Recip Filter ChartChoice
open Complex (I)
open Tangent (Mat)
open ChartTransition (Standard Complement inBasis)
open CriticalAMO.Frame (transfer)
open scoped Real Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e e' k E E' : ℝ} {s u t t' r r' D₀ : ℂ} {c : Construction h e s k}
  {d : Construction h e' (turn h/s) (-k⁻¹)}
  {W V B : ℂ → Mat} {X Y : Mat}

theorem push_output (p : Standard c.D.F W E r t X) (u : ℂ) (z : ℂ) :
    push h s u k (inBasis c.D.F W X) (z+1) =
      push h s u k (inBasis c.D.F W X) z * (transfer (-E : ℝ) (-r) t (project h z))ᵀ := by
  have he : transfer E r t (project h (z+h/2)) =
      -transfer (-E : ℝ) (-r) t (project h z) := by
    rw [project_plus c.N.freq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transfer,Tangent.c0,Tangent.p0,Tangent.q0] <;> ring
  rw [push,push,add_right_comm z,K_one,p.output,he,transpose_neg,mul_neg,neg_mul,
    mul_neg,neg_neg,mul_assoc]

namespace Data
variable (a : Data h e e' k s u)
include a

theorem ordinary (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hw : c.IsOrdinary W)
    (hv : d.IsOrdinary V) :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ z,
      push h s u k (c.D.F.lift W) z = d.D.F.lift V z * L := by
  obtain ⟨P,hp,-,hcap⟩ := a.push_top d hh hd hw
  obtain ⟨L,hL,he⟩ := (ordinary_lift hv).unique (R:=1) (a.lift (ordinary_lift hw))
    d.N.freq (J:=1) (by simp) one_real (by simp)
    (hv.near_top d.N) ((hv.det 0).trans_ne one_ne_zero) hp (by
      filter_upwards [hcap] with t ht z hz
      exact ⟨d.D.F.E z,by rw [SmoothCylinder.Frame.lift,hz],by rw [one_mul,mul_one,ht z hz]⟩)
  exact ⟨L,hL,fun z => by simpa using he z⟩

theorem in_basis (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hw : c.IsOrdinary W)
    (hv : d.IsOrdinary V) (p : Standard c.D.F W E r t X)
    (q : Standard d.D.F V E' r' t' Y) :
    ∃ L : Mat, L.det ≠ 0 ∧ ∀ z,
      push h s u k (inBasis c.D.F W X) z = inBasis d.D.F V Y z * L := by
  obtain ⟨L,hL,he⟩ := a.ordinary hh hd hw hv
  refine ⟨Y⁻¹ * L * X,by simp [det_mul,q.inv,hL,p.inv],fun z => ?_⟩
  rw [show push h s u k (inBasis c.D.F W X) z = push h s u k (c.D.F.lift W) z * X by
    rw [push,push,inBasis,mul_assoc],he,inBasis]
  simp only [mul_assoc,← mul_assoc Y Y⁻¹,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr q.inv),one_mul]

theorem standard (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hw : c.IsOrdinary W)
    (hv : d.IsOrdinary V) (p : Standard c.D.F W E r t X)
    (q : Standard d.D.F V E' r' t' Y) : (r'*t',E') = -(r*t,E) := by
  obtain ⟨L,hL,he⟩ := a.in_basis hh hd hw hv p q
  have hi (z : ℂ) : (1:Mat) * push h s u k (inBasis c.D.F W X) z =
      inBasis d.D.F V Y z * L := by rw [one_mul,he]
  have hz := recover_right d.N.freq p.conjugate hL (read_right q.inv_basis hi q.output
    (push_output p u))
  rw [neg_mul] at hz
  exact hz

theorem mixed (hh : 0 < h) (hd : Gauss.SmallDivisor h) (hw : c.IsOrdinary W)
    (hb : Complement d.D.F B)
    (v : AntiSolution h (realTransfer e' (turn h/s) (-k⁻¹)) B E D₀) : False := by
  obtain ⟨P,hp,hp₀,hcap⟩ := a.push_top d hh hd hw
  obtain ⟨V,b⟩ := AntiRigidity.top_exists hb
  let A := push h s u k (c.D.F.lift W)
  let Q (t : ℂ) := (P t)⁻¹
  have hQ : AnalyticAt ℂ Q 0 := ChartTransition.inverse_analytic hp hp₀
  have hv : AnalyticAt ℂ (fun t => V (project h 1*t)) 0 :=
    b.analytic.comp_of_eq (f := fun t => project h 1*t) (by fun_prop) (mul_zero _)
  have ha := a.lift (ordinary_lift hw)
  have hfactor : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, project h z = t →
      compare A B 1 z = Q t * (ChartTransition.halfGauge (half h z) * V t) := by
    filter_upwards [hcap,b.factor] with t ht hv z hz
    unfold A Q
    rw [ChartChoice.compare,ChartTransition.relative,one_mul,ht z hz,hv z hz,AntiRigidity.front,
      Matrix.mul_inv_rev]
    simp only [mul_assoc,← mul_assoc (d.D.F.E z)⁻¹ (d.D.F.E z),
      nonsing_inv_mul _ (by simp [d.D.F.unimodular] : IsUnit (d.D.F.E z).det),one_mul]
  have hneg (z : ℂ) : compare A B 1 (z+h) = -compare A B 1 z := by
    refine ChartTransition.relative_neg (A := fun z => (1:Mat) * B z) ha.inv ha.input ?_ z
    intro w
    simp only [v.input,one_mul]
  have vanish (i : Fin 2) : compare A B 1 0 i 0 = 0 := by
    let g (t : ℂ) := Q t i 0 * (-(half h 1)⁻¹ * V (project h 1*t) 0 1) +
      Q t i 1 * V t 1 0
    have hg : AnalyticAt ℂ g 0 :=
      ((entry hQ i 0).mul (analyticAt_const.mul (entry hv 0 1))).add
        ((entry hQ i 1).mul (entry b.analytic 1 0))
    refine half_zero (f := fun z => compare A B 1 z i 0) d.N.freq
      (entire_iff.mp (ha.entire_compare (anti_lift v) 1) i 0)
      (fun z => congrArg (fun T : Mat => T i 0) (hneg z))
      (fun z => congrArg (fun T : Mat => T i 0) (ha.real_compare (anti_lift v) one_real z))
      hg ?_ 0
    filter_upwards [hfactor,harper_first b v] with t ht hp z hz
    rw [ht z hz]
    simp [g,ChartTransition.halfGauge,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Fin.sum_univ_two,hp]
    rw [← hz,← half_sq]
    have hn := half_ne h z
    field_simp
  apply ha.inv_compare (anti_lift v) (J:=1) (by simp) 0
  change (compare A B 1 0).det = 0
  rw [det_fin_two,vanish 0,vanish 1]
  ring

end Data
end CriticalAMO.Monodromy.DGauge
