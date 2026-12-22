module

public import AA_W1Decode

/-! # Injectivity and chart inversion on the signed finite surface -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind
open Monodromy (Point)
open scoped ComplexConjugate

variable {h : ℝ} {p q : Point}

theorem height_inj {k l : ℝ} (he : wave (height k) = wave (height l)) : k = l := by
  obtain ⟨j,hj⟩ := wave_eq.mp he
  have hu : (-1:ℝ) < (j:ℝ) ∧ (j:ℝ) < 1 := by
    constructor <;> linarith [(height_mem k).1,(height_mem k).2,(height_mem l).1,(height_mem l).2]
  have hj' : (-1:ℤ) < j ∧ j < 1 := by exact_mod_cast hu
  have : j = 0 := by omega
  rw [this,Int.cast_zero,mul_zero,add_zero] at hj
  simpa only [coupling_height] using congrArg coupling hj

theorem hor_inj (he : wave (signX h p) = wave (signX h q)) :
    xi h p = xi h q ∧ (signX h p = signX h q ∨ xi h p = 1) := by
  obtain ⟨j,hj⟩ := wave_eq.mp he
  have hp := abs_le.mp ((xi_abs h p).le.trans (xi_mem h p).2)
  have hq := abs_le.mp ((xi_abs h q).le.trans (xi_mem h q).2)
  have hu : (-1:ℝ) ≤ (j:ℝ) ∧ (j:ℝ) ≤ 1 := by
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
  have hj' : (-1:ℤ) ≤ j ∧ j ≤ 1 := by exact_mod_cast hu
  rw [← xi_abs,← xi_abs h q]
  obtain ⟨hlo,hhi⟩ := hj'
  interval_cases j
  · norm_num at hj
    rw [show signX h p = -1 by linarith [hp.1,hq.2],show signX h q = 1 by linarith [hp.1,hq.2]]
    norm_num
  · norm_num at hj
    simp [hj]
  · norm_num at hj
    rw [show signX h p = 1 by linarith [hp.2,hq.1],show signX h q = -1 by linarith [hp.2,hq.1]]
    norm_num

theorem pos_inj (he : same (pos h p) (pos h q)) : p = q := by
  obtain ⟨hx,hy⟩ := Prod.mk.inj (same_iff.mp he)
  have hk : p.k = q.k := height_inj hy
  obtain ⟨hxi,hsx⟩ := hor_inj hx
  have hE : E h p = E h q := by
    apply arctan_injective
    rw [← xi_identity,← xi_identity,hk,hxi]
  have him : (u h p).im = (u h q).im := by
    apply mul_left_cancel₀ (by positivity : 2*(1+q.k^2) ≠ 0)
    rw [E_im,← hk,E_im,hE]
  have hre : (u h p).re = (u h q).re := by
    have he' := congrArg (fun z : ℝ => z^2) ((u_unit h p).trans (u_unit h q).symm)
    simp only [Complex.sq_norm,Complex.normSq_apply,him,add_left_inj,← sq] at he'
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ he' with ht|ht
    · exact ht
    by_cases hz : (u h p).re = 0
    · linarith
    have hn := mt xi_seam_iff.mpr hz
    have hneq : xi h p ≠ 0 := fun e => hn (.inl e)
    have hs := hsx.resolve_right (fun e => hn (.inr e))
    unfold signX at hs
    rw [← hxi] at hs
    rcases lt_or_gt_of_ne hz with hne|hne
    · rw [ite_eq_right (not_le.mpr hne),ite_eq_left (by linarith : 0 ≤ (u h q).re)] at hs
      exact (hneq (by linarith)).elim
    rw [ite_eq_left hne.le,ite_eq_right (by linarith : ¬0 ≤ (u h q).re)] at hs
    exact (hneq (by linarith)).elim
  have hs : p.s = q.s := by
    have hu : u h p = u h q := Complex.ext hre him
    rw [u,u,hk] at hu
    exact (div_left_inj₀ (Angle.phase_ne _)).mp hu
  have he' : p.e = q.e := by
    by_cases h₀ : q.k = 0
    · simpa [E,hk,h₀] using hE
    have hp := AntiDecay.surface_im p.phase_unit p.surface
    rw [hk,hs,AntiDecay.surface_im q.phase_unit q.surface,neg_inj] at hp
    exact mul_left_cancel₀ h₀ hp.symm
  cases p
  cases q
  congr

theorem u_point {z : P} (hz : z ∈ cell) : u h (point h z hz) = untwisted z := by
  change phase h z / Angle.phase (delta h (height (coupling z.2))) = untwisted z
  rw [height_coupling hz.2.1,delta_cell hz.2.1,phase,mul_div_cancel_right₀ _ (Angle.phase_ne _)]

theorem E_point {z : P} (hz : z ∈ cell) : E h (point h z hz) = energy z := by
  by_cases hk : coupling z.2 = 0
  · have h₀ := (coupling_zero_iff hz.2.1).mp hk
    have hy : |z.2| ≤ 1/4 := by rw [h₀]; norm_num
    have hk' : (point h z hz).k = 0 := hk
    rw [E,ite_eq_left hk']
    exact physical_center hy
  have he := E_im h (point h z hz)
  rw [u_point] at he
  change 2*(1+coupling z.2^2)*(untwisted z).im = -(coupling z.2*E h (point h z hz)) at he
  simp only [untwisted,Energy.phase,Complex.add_im,Complex.ofReal_im,Complex.mul_im,
    Complex.ofReal_re,Complex.I_im,zero_mul,mul_one,add_zero,zero_add,Energy.r] at he
  rw [mul_div_cancel₀ _ (by positivity),neg_inj,mul_comm] at he
  exact mul_left_cancel₀ hk he.symm

theorem angle_cell {z : P} (hz : z ∈ cell) : angle z ∈ Ioo (-(π/2)) (π/2) := by
  have hc := cap_pos z.2
  by_cases hy : z.2 = 0
  · have hx := hz.2.2 hy
    unfold angle
    exact ⟨by nlinarith [hx.2, cap_upper z.2],by nlinarith [hx.1, cap_upper z.2]⟩
  have hk := mt (coupling_zero_iff hz.2.1).mp hy
  have hu : cap z.2 < π/2 := by rw [cap_formula hk]; exact arctan_lt_pi_div_two _
  unfold angle
  exact ⟨by nlinarith [hz.1.2],by nlinarith [hz.1.1]⟩

theorem pos_point {z : P} (hz : z ∈ cell) : pos h (point h z hz) = z := by
  have hr : 0 ≤ (u h (point h z hz)).re := by
    rw [u_point]
    simp [untwisted,Energy.phase]
  have hk : height (point h z hz).k = z.2 := height_coupling hz.2.1
  apply Prod.ext _ hk
  change signX h (point h z hz) = z.1
  rw [signX,ite_eq_left hr,xi,E_point,hk,energy,
    arctan_tan (angle_cell hz).1 (angle_cell hz).2,angle,
    mul_div_cancel_right₀ _ (cap_pos z.2).ne']
  ring

end CriticalAMO.Winding.Decode
