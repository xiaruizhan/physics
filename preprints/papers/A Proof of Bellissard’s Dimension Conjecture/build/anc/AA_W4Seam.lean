module

public import AA_W4Loop
public import AA_WindingSeam
public import AA_WindingContinuity

/-! # Calibration of the true reciprocal seam, including h = 0 (W4) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding.Chart
open Complex GaussianEnd ConePositive intervalIntegral
open Monodromy (Point)
open scoped Real ComplexConjugate

variable {p q : Point}

theorem reflect_loop (he : q.e = p.e) (hs : q.s.re = p.s.re) (hk : q.k = -p.k) (x : ℝ) :
    loop q (1-x) = loop p x := by
  have hξ : phase (↑(1-x) : ℂ) = conj (phase x) := by
    have ht : conj (phase x) = (phase x)⁻¹ := by
      simpa only [conj_ofReal] using RealUpper.phase_conj x
    rw [ht,ofReal_sub,ofReal_one,sub_eq_neg_add,GaussianEnd.phase_unit]
    simp [phase,exp_neg]
  have hr : r q.k = r p.k := by simp [r,hk]
  have hm : matrix q (1-x) = matrix p x := by
    rw [matrix_eq,matrix_eq,hξ,he,hs]
    simp [physical,hk,r]
  apply Lift.ext
  · exact hm
  simp [angle,center,he,hs,hr,hm]

theorem label_zero_reflect (he : q.e = p.e) (hs : q.s.re = p.s.re) (hk : q.k = -p.k) :
    label 0 q = label 0 p := by
  have ht (n : ℕ) (x : ℝ) : (loop q).iter 0 n (1-x) = (loop p).iter 0 n x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Loop.iter_succ,Loop.iter_succ,mul_zero,add_zero,add_zero,ih,reflect_loop he hs hk]
  have hu (n : ℕ) : (loop q).avg 0 n = (loop p).avg 0 n := by
    have hh : (fun x => (loop q).theta 0 n (1-x)) = (loop p).theta 0 n := by
      funext x
      rw [Loop.theta,Loop.theta,ht]
    rw [Loop.avg,Loop.avg,← hh]
    simp
  simp only [label,Loop.U,hu]

end CriticalAMO.RealWinding.Chart

namespace CriticalAMO.Winding
open Set LabelLattice RealWinding
open Monodromy (Point)
open scoped Real ComplexConjugate

noncomputable def cellLabel (h : ℝ) (p : P) : ℝ := by
  classical
  exact if hp : p ∈ cell then Chart.label h (point h p hp) else p.1

theorem cellLabel_eq {p : P} (h : ℝ) (hp : p ∈ cell) :
    cellLabel h p = Chart.label h (point h p hp) := by simp [cellLabel,hp]

theorem cellLabel_zero : ∀ h ∈ Ico (0:ℝ) 1, cellLabel h 0 = 0 := by
  intro h _
  simp [cellLabel,cell]

theorem cellLabel_bound : ∀ h ∈ Ico (0:ℝ) 1,
    ∀ p ∈ (Icc (0:ℝ) 1 ×ˢ Icc (-(1/2:ℝ)) (1/2)), |cellLabel h p| ≤ 5/2 := by
  intro h _ p hp
  by_cases ha : p ∈ cell
  · rw [cellLabel_eq h ha]
    exact Chart.label_bound _ _
  simp [cellLabel,ha,abs_of_nonneg hp.1.1]
  linarith [hp.1.2]

theorem cellLabel_interior : ContinuousOn (fun z : ℝ × P => cellLabel z.1 z.2)
    (Ico (0:ℝ) 1 ×ˢ cell) := by
  let S := Ico (0:ℝ) 1 ×ˢ cell
  let F := fun z : S => point z.val.1 z.val.2 z.property.2
  have hc : Continuous (fun z : S => ((F z).e,(F z).s,(F z).k)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (chart_cont (z:=z.val) z.property.2).comp continuous_subtypeVal.continuousAt
  apply continuousOn_iff_continuous_domRestrict.mpr
  have hu := Chart.label_cont (p:=F) hc.fst hc.snd.fst hc.snd.snd
    (continuous_subtypeVal (p:=fun z => z ∈ S)).fst
    (fun z => phase_ne_neg_one z.property.1 z.property.2)
  exact hu.congr fun z => (cellLabel_eq _ z.property.2).symm

theorem reciprocal_modulus {p q : Point} {h : ℝ} (hk : p.k = -1)
    (hs : q.s = Recip.turn h / p.s) (ht : q.k = -p.k⁻¹) :
    ∃ a : ℤ, Chart.label h q - Chart.label h p - h = (a:ℝ) := by
  have hsn : q.s ≠ 0 := norm_ne_zero_iff.mp (q.phase_unit.trans_ne one_ne_zero)
  have htn : (Complex.I*q.k:ℂ) ≠ 0 := by simp [ht,hk]
  have he : (q.e:ℂ) = ChartTransition.nextE (Recip.turn h) p.s (Complex.I*p.k) := by
    rw [ChartTransition.next_energy,(ChartTransition.surface_iff hsn htn).mp q.surface,hs,ht]
    simp [ChartTransition.energy,ChartTransition.nextS,ChartTransition.nextT,
      _root_.mul_inv_rev,hk,div_eq_mul_inv]
    ring
  obtain ⟨a,ha⟩ := Recip.change_degree (show p.k ≠ 0 by simp [hk]) p.phase_unit p.surface he
    (Chart.loop p) (Chart.loop q) (fun _ => rfl)
    (fun x => by rw [← hs,← ht]; rfl)
  norm_num [Recip.index,hk] at ha
  refine ⟨-a,?_⟩
  rw [Chart.label,Chart.label,ha,Int.cast_neg]
  field_simp
  ring

theorem seam_modulus {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : ℝ) :
    ∃ a : ℤ, cellLabel h (x,1/2) - cellLabel h (x,-(1/2)) - h = (a:ℝ) := by
  have hp : (x,(-(1/2):ℝ)) ∈ cell := ⟨hx,by norm_num,by norm_num⟩
  have hq : (x,(1/2:ℝ)) ∈ cell := ⟨hx,by norm_num,by norm_num⟩
  rw [cellLabel_eq h hp,cellLabel_eq h hq]
  refine reciprocal_modulus coupling_minus_half ?_ (seam_change (h:=h) hx).2
  simpa only [point,RotationJet.Angle.phase,Circle.coe_exp,Recip.turn,Complex.ofReal_mul]
    using (seam_change (h:=h) hx).1

theorem seam_reference :
    cellLabel 0 (1/2,1/2) = cellLabel 0 (1/2,-(1/2)) := by
  have hp : ((1/2:ℝ),(-(1/2):ℝ)) ∈ cell := ⟨by norm_num,by norm_num,by norm_num⟩
  have hq : ((1/2:ℝ),(1/2:ℝ)) ∈ cell := ⟨by norm_num,by norm_num,by norm_num⟩
  have ha (y : ℝ) : phase 0 (1/2,y) = 1 := by
    norm_num [phase,untwisted,energy,angle,RotationJet.Energy.phase,RotationJet.Energy.r,
      RotationJet.Angle.phase,twist]
  have hb (y : ℝ) : physical 0 (1/2,y) = 0 := by
    rw [physical,ha]
    norm_num [energy,angle]
  rw [cellLabel_eq 0 hp,cellLabel_eq 0 hq]
  apply Chart.label_zero_reflect
  · simp only [point,hb]
  · simp only [point,ha]
  · simp only [point,coupling_half,coupling_minus_half,neg_neg]

theorem cellLabel_seam : ∀ h ∈ Ico (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1,
    cellLabel h (x,1/2) = cellLabel h (x,-(1/2)) + h := by
  intro h hh x hx
  let S := Ico (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let F := fun z : ℝ × ℝ => cellLabel z.1 (z.2,1/2) - cellLabel z.1 (z.2,-(1/2)) - z.1
  have hc (y : ℝ) (hy : |y| = 1/2) : ContinuousOn
      (fun z : ℝ × ℝ => cellLabel z.1 (z.2,y)) S := by
    apply cellLabel_interior.comp (f:=fun z : ℝ × ℝ => (z.1,z.2,y)) (by fun_prop)
    intro z hz
    refine ⟨hz.1,hz.2,hy.le,?_⟩
    intro he
    change y = 0 at he
    rw [he,abs_zero] at hy
    norm_num at hy
  have hd : ContinuousOn F S :=
    ((hc _ (by norm_num)).sub (hc _ (by norm_num))).sub continuous_fst.continuousOn
  have he : F '' S ⊆ range (fun n : ℤ => (n:ℝ)) := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩ := seam_modulus hz.2 z.1
    exact ⟨n,hn.symm⟩
  have hr : F (h,x) = F (0,1/2) :=
    (countable_range (fun n : ℤ => (n:ℝ))).isTotallyDisconnected _ he
      ((isPreconnected_Ico.prod isPreconnected_Icc).image F hd)
      (mem_image_of_mem _ (show (h,x) ∈ S from ⟨hh,hx⟩))
      (mem_image_of_mem _ (show ((0:ℝ),(1/2:ℝ)) ∈ S by norm_num [S]))
  dsimp only [F] at hr
  linarith [seam_reference]

end CriticalAMO.Winding
