module

public import AA_W1Decode

/-! # The inverse coordinates and the signed changes of chart (W2) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind
open Monodromy (Point)
open scoped ComplexConjugate

variable {h : ℝ} {p q : Point}

theorem pos_flip (he : q.e = p.e) (hs : q.s = -p.s) (hk : q.k = -p.k) :
    same (pos h q) (-(pos h p)) := by
  have hu : u h q = -u h p := by simp [u,hk,height_neg,hs,delta,ramp,neg_div]
  have hE : E h q = E h p := by simp [E,he,hk,hu,div_neg,neg_div]
  have hxi : xi h q = xi h p := by simp [xi,hk,height_neg,hE,cap]
  apply same_iff.mpr
  apply Prod.ext
  · change wave (signX h q) = wave (-(signX h p))
    rw [signX,hu,Complex.neg_re,hxi,signX]
    rcases lt_trichotomy (u h p).re 0 with hr|hr|hr
    · rw [ite_eq_left (neg_nonneg.mpr hr.le),ite_eq_right (not_le.mpr hr),neg_neg]
    · rw [ite_eq_left (neg_nonneg.mpr hr.le),ite_eq_left hr.ge]
      exact signX_seam hr
    rw [ite_eq_right (not_le.mpr (neg_lt_zero.mpr hr)),ite_eq_left hr.le]
  · change wave (height q.k) = wave (-height p.k)
    rw [hk,height_neg]

theorem pos_J (he : q.e = -p.e) (hs : q.s = -p.s) (hk : q.k = p.k) :
    same (pos h q) (pos h p + embed (1,0)) := by
  have hu : u h q = -u h p := by simp [u,hk,hs,neg_div]
  have hE : E h q = -E h p := by simp [E,he,hk,hu,neg_div]; split <;> ring
  have hxi : xi h q = 1 - xi h p := by rw [xi,hk,hE,arctan_neg,xi]; ring
  apply same_iff.mpr
  apply Prod.ext
  · change wave (signX h q) = wave (signX h p + (↑(1:ℤ) : ℝ))
    rw [signX,hu,Complex.neg_re,hxi,signX,Int.cast_one]
    rcases lt_trichotomy (u h p).re 0 with hr|hr|hr
    · rw [ite_eq_left (neg_nonneg.mpr hr.le),ite_eq_right (not_le.mpr hr)]
      ring_nf
    · rw [ite_eq_left (neg_nonneg.mpr hr.le),ite_eq_left hr.ge]
      rcases xi_seam_iff.mp hr with hv|hv
      · simp [hv]
      exact wave_eq.mpr ⟨-1,by norm_num [hv]⟩
    rw [ite_eq_right (not_le.mpr (neg_lt_zero.mpr hr)),ite_eq_left hr.le]
    exact wave_eq.mpr ⟨-1,by push_cast; ring⟩
  · simp [pos,wrap,embed,hk]

theorem height_reciprocal {k : ℝ} (hk : k ≠ 0) :
    (0 < height k ∧ height (-k⁻¹) = height k - 1) ∨
    (height k < 0 ∧ height (-k⁻¹) = height k + 1) := by
  rcases hk.lt_or_gt with hn|hp
  · right
    rw [height_neg,height,height,arctan_inv_of_neg hn]
    exact ⟨div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (by
      simpa using arctan_strictMono hn)) pi_pos,by field_simp; ring⟩
  left
  rw [height_neg,height,height,arctan_inv_of_pos hp]
  exact ⟨div_pos (mul_pos (by norm_num) (arctan_pos.mpr hp)) pi_pos,by field_simp; ring⟩

theorem delta_reciprocal {k : ℝ} (hk : k ≠ 0) :
    delta h (height k) + delta h (height (-k⁻¹)) = π*h := by
  have hr : |height (-k⁻¹)| = 1-|height k| := by
    obtain ⟨hl,hu⟩ := height_mem k
    rcases height_reciprocal hk with ⟨hp,hp'⟩|⟨hn,hn'⟩
    · rw [hp',abs_of_nonpos (by linarith : height k - 1 ≤ 0),abs_of_pos hp]
      ring
    rw [hn',abs_of_nonneg (by linarith : 0 ≤ height k + 1),abs_of_neg hn]
    ring
  rw [delta,delta,← mul_add]
  suffices ramp (height k) + ramp (height (-k⁻¹)) = 1 by rw [this,mul_one]
  rw [ramp,ramp,hr]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem reciprocal_u (hk : p.k ≠ 0) (hs : q.s = Angle.phase (π*h) / p.s)
    (hq : q.k = -p.k⁻¹) : u h q = conj (u h p) := by
  have hp : p.s ≠ 0 := norm_ne_zero_iff.mp (p.phase_unit.trans_ne one_ne_zero)
  have hh : Angle.phase (π*h) = Angle.phase (delta h (height p.k)) *
      Angle.phase (delta h (height (-p.k⁻¹))) := by
    rw [← delta_reciprocal (h:=h) hk]
    simp [Angle.phase,Circle.exp_add]
  rw [← Complex.inv_eq_conj (u_unit h p),u,u,hs,hq,hh,inv_div]
  field_simp [Angle.phase_ne]

theorem reciprocal_E (hk : p.k ≠ 0) (hs : q.s = Angle.phase (π*h) / p.s)
    (hq : q.k = -p.k⁻¹) : E h q = E h p := by
  have hq' : q.k ≠ 0 := by simp [hq,hk]
  rw [E,ite_eq_right hq',reciprocal_u hk hs hq,Complex.conj_im,hq,
    E,ite_eq_right hk]
  field_simp
  ring

theorem pos_reciprocal (hk : p.k ≠ 0) (hs : q.s = Angle.phase (π*h) / p.s)
    (hq : q.k = -p.k⁻¹) : same (pos h q) (pos h p + embed (0,1)) := by
  have hcap : cap (height q.k) = cap (height p.k) := by
    rw [hq]
    rcases height_reciprocal hk with ⟨_,hp⟩|⟨_,hp⟩
    · rw [hp]
      simpa [sub_eq_add_neg] using cap_period (height p.k) (-1)
    rw [hp]
    simpa using cap_period (height p.k) 1
  have hxi : xi h q = xi h p := by rw [xi,reciprocal_E hk hs hq,hcap,xi]
  have hx : signX h q = signX h p := by
    rw [signX,reciprocal_u hk hs hq,Complex.conj_re,hxi,signX]
  apply same_iff.mpr
  apply Prod.ext
  · simp [wrap,pos,hx,embed]
  change wave (height q.k) = wave (height p.k + (↑(1:ℤ) : ℝ))
  rw [hq,Int.cast_one]
  rcases height_reciprocal hk with ⟨_,hp⟩|⟨_,hp⟩
  · exact wave_eq.mpr ⟨-1,by rw [hp]; push_cast; ring⟩
  rw [hp]

end CriticalAMO.Winding.Decode
