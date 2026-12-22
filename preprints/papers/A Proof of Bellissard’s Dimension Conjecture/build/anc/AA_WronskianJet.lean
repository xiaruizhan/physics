module

public import AA_WronskianSelf
public import AA_CenterSlope

/-! # Velocity coefficient of the finite-period tangent -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge
open Tangent (Jet Mat c0 p0 q0 paramJet gauge)
open Complex (I)

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k d : ℝ} {s : ℂ}

def coeff (k : ℝ) : ℂ := I * r k / 2

def deltaT (J : Jet) : ℂ :=
  (J.2.1 1 0 + J.2.1 0 1 - J.2.2 0 1 - J.2.2 1 0)/2

def tMoment (k : ℝ) (A : Mat) : ℂ :=
  (I*k)*(A 0 0 - A 1 1) + A 0 1 - A 1 0

theorem tMoment_rank {x y : ℂ} (h : RealPlane k x y) :
    tMoment k (rankJ x y) = -(r k:ℂ)*↑(‖x‖^2 + ‖y‖^2) := by
  push_cast
  rw [← Complex.mul_conj', ← Complex.mul_conj']
  simp [tMoment,rankJ]
  linear_combination -x*h.1 - y*h.2

theorem deltaT_sum (e s t de ds u : ℂ) (H : Mat) :
    deltaT (u • paramJet s t de ds I + gauge (c0 e s t) (p0 t) (q0 t) H) = u*I := by
  simp [deltaT, paramJet,Tangent.gauge_apply,Tangent.comm,p0,q0,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  ring

theorem velocity_span (hr : Energy.r e k ^ 2 < 1) (d : ℝ)
    {W : Jet} (hw : W ∈ Tangent.V (c0 e (Energy.phase 1 e k) (I*k)) (p0 (I*k)) (q0 (I*k))) :
    ∃ (u v : ℂ) (H : Mat), W =
    u • (Energy.chart 1).velocity e k d + v • Response.H e (Energy.phase 1 e k) k +
      gauge (c0 e (Energy.phase 1 e k) (I*k)) (p0 (I*k)) (q0 (I*k)) H := by
  let s := Energy.phase 1 e k
  have hs : s ≠ 0 := norm_ne_zero_iff.mp (by
    rw [show ‖s‖ = 1 from (Energy.surface (ε:=1) (by simp) hr.le).1]; exact one_ne_zero)
  let T := Tangent.V (c0 e s (I*k)) (p0 (I*k)) (q0 (I*k))
  let D := (Energy.chart 1).velocity e k d
  let E := Response.H e s k
  have hD : D ∈ T := by
    apply Tangent.paramJet_mem
    have h := Energy.tangent (ε:=1) (by simp) hr d
    unfold Response.beta at h
    simp only [Energy.chart]
    linear_combination h
  have hE : E ∈ T := by
    apply Tangent.paramJet_mem
    unfold Response.beta
    ring
  have hi : Tangent.wedge (Tangent.coords e s (I*k) D) (Tangent.coords e s (I*k) E) ≠ 0 := by
    rw [show D = paramJet s (I*k) d (Energy.ds 1 e k d) I from rfl]
    simp only [E,Response.H,Tangent.coords_paramJet,
      Tangent.wedge,Response.beta]
    by_cases ht : I*(k:ℂ) = 0
    · simp [ht,hs]
    · simp only [ite_eq_right ht]
      convert (show -2*s^2*(I*k)^2*I ≠ 0 by
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
          (pow_ne_zero _ hs)) (pow_ne_zero _ ht)) Complex.I_ne_zero) using 1
      ring
  obtain ⟨u,v,huv⟩ := Tangent.exists_coords hi (Tangent.coords e s (I*k) W)
  have hm := Tangent.gauge_of_coords_zero hs (T.sub_mem hw
    (T.add_mem (T.smul_mem u hD) (T.smul_mem v hE))) (by rw [map_sub,huv,sub_self])
  obtain ⟨H,hH⟩ := hm
  exact ⟨u,v,H,by rw [hH,add_sub_cancel]⟩

namespace Cycle
variable (c : Cycle S h e s k)

theorem deltaT_jet : deltaT c.jet = -(r k:ℂ)/2 := by
  have ht : deltaT c.jet = tMoment k c.U := by
    simp [deltaT,jet,Deformation.jet,Tangent.comm,p0,q0,tMoment,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two]
    ring
  have he : tMoment k c.U * 2 = ∑ i,tMoment k (c.A i) := by
    simp [tMoment,U,Matrix.sum_apply,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    ring
  have hh : ∑ i,tMoment k (c.A i) = -(r k:ℂ) := by
    simp only [A,fun i => tMoment_rank (c.plane i), ← Finset.mul_sum,← Complex.ofReal_sum,
      c.mass,Complex.ofReal_one,mul_one]
  rw [ht]
  exact (eq_div_iff two_ne_zero).mpr (he.trans hh)

theorem velocity_gauge (c : Cycle S h e (Energy.phase 1 e k) k)
    (hr : Energy.r e k ^ 2 < 1) (hc : c.Responds ((Energy.chart 1).velocity e k d)) :
    ∃ H : Mat, c.jet = coeff k • (Energy.chart 1).velocity e k d +
      gauge (c0 e (Energy.phase 1 e k) (I*k)) (p0 (I*k)) (q0 (I*k)) H := by
  have hs : Surface e (Energy.phase 1 e k) k := (Energy.surface (ε:=1) (by simp) hr.le).2
  obtain ⟨u,v,H,hu⟩ := velocity_span hr d (c.jet_mem hs)
  have hl := c.self_pairing hs
  rw [hu,c.L_add,c.L_add,c.L_smul,c.L_smul,hc.1,hc.2,c.L_gauge hs,
    mul_zero,zero_add,add_zero] at hl
  have hv : v = 0 := (mul_eq_zero.mp hl).resolve_right (by exact_mod_cast (r_pos k).ne')
  rw [hv,zero_smul,add_zero] at hu
  have ht := c.deltaT_jet
  rw [hu] at ht
  simp only [Chart.velocity,Energy.chart,deltaT_sum] at ht
  have hcoe : u = coeff k := by
    unfold coeff
    linear_combination u*Complex.I_sq - I*ht
  exact ⟨H,hcoe ▸ hu⟩

end Cycle

def basis (e s t : ℂ) (U X : Mat) (η : ℂ) : Mat :=
  let C := Deformation.middle (c0 e s t) (q0 t) U X η
  !![(C 0 1 + C 1 0 - (e-2*s*t)*(U 0 1 + U 1 0))/(2*s), -U 0 1; U 1 0, 0]

theorem basis_eq {e s t de ds u η : ℂ} {U X H : Mat} (hs : s ≠ 0)
    (h : Deformation.jet (c0 e s t) (p0 t) (q0 t) U X η =
      u • paramJet s t de ds I + gauge (c0 e s t) (p0 t) (q0 t) H) :
    basis e s t U X η = H - H 1 1 • (1 : Mat) := by
  have hp := congrArg (fun V : Jet => V.2.1 0 1) h
  have hq := congrArg (fun V : Jet => V.2.2 1 0) h
  have ha := congrArg (fun V : Jet => V.1 0 1) h
  have hb := congrArg (fun V : Jet => V.1 1 0) h
  simp [Deformation.jet,paramJet,Tangent.gauge_apply,Tangent.comm,p0,q0,Matrix.mul_apply,
    Matrix.vecMul,dotProduct,Fin.sum_univ_two] at hp hq ha hb
  simp [c0] at ha hb
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basis,hp,hq]
  apply (div_eq_iff (mul_ne_zero two_ne_zero hs)).mpr
  unfold c0 q0 at *
  linear_combination ha + hb

namespace Cycle

theorem velocity_basis (c : Cycle S h e (Energy.phase 1 e k) k)
    (hr : Energy.r e k ^ 2 < 1) (hc : c.Responds ((Energy.chart 1).velocity e k d)) :
    c.jet = coeff k • (Energy.chart 1).velocity e k d +
      gauge (c0 e (Energy.phase 1 e k) (I*k)) (p0 (I*k)) (q0 (I*k))
        (basis e (Energy.phase 1 e k) (I*k) c.U c.X (Chambers.root h)) := by
  have hs : Energy.phase 1 e k ≠ 0 := norm_ne_zero_iff.mp (by
    rw [show ‖Energy.phase 1 e k‖ = 1 from (Energy.surface (ε:=1) (by simp) hr.le).1]
    exact one_ne_zero)
  obtain ⟨H,hH⟩ := c.velocity_gauge hr hc
  have he := basis_eq (H:=H) (de:=d) (ds:=Energy.ds 1 e k d) (u:=coeff k) (e:=e)
    (t:=I*k) (U:=c.U) (X:=c.X) (η:=Chambers.root h) hs hH
  rw [he,map_sub,map_smul,hH]
  simp [Tangent.gauge_apply,Tangent.comm]

end Cycle
end CriticalAMO.Wronskian
