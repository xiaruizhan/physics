module

public import AA_ChartComparison

/-! # Single-valuedness of the constructed two-chart graph (Frame §4)

The comparison applies even when the germ, seam, radius and basis
were selected independently on the two sides.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix SmoothCylinder RealUpper
open Tangent (Mat)
open Complex (I)
open ChartTransition (Standard Complement inBasis)
open CriticalAMO.Frame (transfer recover)
open FrameSection.Translation (harperMatrix)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' E E' : ℝ} {s s' u u' t t' D D' : ℂ}
  {c : Construction h e s k} {d : Construction h e' s' k'}
  {X Y J R L : Mat} {A B W V : ℂ → Mat}

namespace ChartChoice

theorem read_right {P Q : ℂ → Mat} (ha : ∀ z, (A z).det ≠ 0)
    (he : ∀ z, J * B z = A z * L)
    (hp : ∀ z, A (z+1) = A z * P z) (hq : ∀ z, B (z+1) = B z * Q z) (z : ℂ) :
    P z * L = L * Q z := by
  have hx := he (z+1)
  rw [hp,hq,← mul_assoc,he] at hx
  simpa only [← mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (ha z)),one_mul]
    using congrArg (fun T : Mat => (A z)⁻¹ * T) hx.symm

theorem positive_parameter (ht : conj t = -t) : 1 - t^2 ≠ 0 := by
  have ha := Complex.mul_conj' t
  rw [ht,mul_neg,← sq] at ha
  rw [sub_eq_add_neg,ha]
  exact_mod_cast (show (1 : ℝ) + ‖t‖^2 ≠ 0 by positivity)

theorem recover_right (hh : h ≠ 0) (ht : conj t' = -t') (hl : L.det ≠ 0)
    (he : ∀ z, (transfer E u t (project h z))ᵀ * L =
      L * (transfer E' u' t' (project h z))ᵀ) : (u*t,E) = (u'*t',E') := by
  have hi : IsUnit Lᵀ.det := by simp [hl]
  obtain ⟨hE,hb⟩ := recover (e := E') (s := u') (e' := E) (s' := u) (t' := t)
    (positive_parameter ht) (nonsing_inv_mul _ hi) (mul_nonsing_inv _ hi) (by
      intro ξ hξ
      simpa only [transpose_mul,transpose_transpose,project_sheet hh hξ hξ]
        using congrArg Matrix.transpose (he (sheet h ξ ξ)).symm)
  exact Prod.ext hb.symm (Complex.ofReal_injective hE.symm)

theorem Aligned.standard (a : Aligned c d J R) (hw : c.IsOrdinary W)
    (hv : d.IsOrdinary V) (p : Standard c.D.F W E u t X)
    (q : Standard d.D.F V E' u' t' Y) : (u*t,E) = (u'*t',E') := by
  obtain ⟨Z,hz,he⟩ := a.ordinary hw hv
  let L := X⁻¹ * Z * Y
  have hl : L.det ≠ 0 := by simp [L,det_mul,p.inv,hz,q.inv]
  have hi (z : ℂ) : J * inBasis d.D.F V Y z = inBasis c.D.F W X z * L := by
    rw [inBasis,inBasis,← mul_assoc,he]
    simp only [L,mul_assoc,← mul_assoc X X⁻¹,mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr p.inv),one_mul]
  exact recover_right c.N.freq q.conjugate hl (read_right p.inv_basis hi p.output q.output)

theorem harper_energy {H ξ : ℂ} (hl : L.det ≠ 0)
    (he : harperMatrix E H ξ * L = L * harperMatrix E' H ξ) : E = E' := by
  have hu := isUnit_iff_ne_zero.mpr hl
  have ht : (harperMatrix E H ξ).trace = (harperMatrix E' H ξ).trace := by
    calc
      _ = ((harperMatrix E H ξ * L) * L⁻¹).trace := by
        rw [mul_assoc,mul_nonsing_inv _ hu,mul_one]
      _ = _ := by rw [he,trace_mul_comm,← mul_assoc,nonsing_inv_mul _ hu,one_mul]
  simpa [harperMatrix,trace_fin_two] using ht

theorem Aligned.harper (a : Aligned c d J R) (ha : Complement c.D.F A)
    (hb : Complement d.D.F B) (v : AntiSolution h (realTransfer e s k) A E D)
    (w : AntiSolution h (realTransfer e' s' k') B E' D') : E = E' := by
  obtain ⟨L,hl,he⟩ := a.anti ha hb v w
  exact harper_energy hl (read_right ha.det he v.output w.output 0)

end ChartChoice

variable {q q' : ChartPoint}

theorem Construction.Hits.output_unique (hc : c.Hits q) (hd' : d.Hits q')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (hs : ‖s‖ = 1) (hs' : ‖s'‖ = 1) (h₀ : k = 0 → s = -1) (h₀' : k' = 0 → s' = -1)
    (hp : (s*(I*k),e) = (s'*(I*k'),e')) : q = q' := by
  obtain ⟨J,R,a⟩ := ChartChoice.aligned c d hh hd hs hs' h₀ h₀' hp
  cases q <;> cases q'
  · obtain ⟨_,_,_,_,_,hw,p,rfl⟩ := hc
    obtain ⟨_,_,_,_,_,hv,u,rfl⟩ := hd'
    exact congrArg Sum.inl (a.standard hw hv p u)
  · obtain ⟨_,_,_,_,_,hw,-,-⟩ := hc
    obtain ⟨-,_,_,hb,v⟩ := hd'
    exact (a.mixed hw hb v).elim
  · obtain ⟨-,_,_,ha,u⟩ := hc
    obtain ⟨_,_,_,_,_,hv,-,-⟩ := hd'
    obtain ⟨_,_,b⟩ := ChartChoice.aligned d c hh hd hs' hs h₀' h₀ hp.symm
    exact (b.mixed hv ha u).elim
  · obtain ⟨-,_,_,ha,u⟩ := hc
    obtain ⟨-,_,_,hb,v⟩ := hd'
    exact congrArg Sum.inr (a.harper ha hb u v)

/-- Together with input uniqueness this makes the graph a partial
bijection, without making a choice of a construction at each point. -/
theorem ChartGraph.output_unique {p : ℂ × ℝ}
    (hp : ChartGraph h p q) (hp' : ChartGraph h p q')
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : q = q' := by
  obtain ⟨_,_,_,_,hs,-,h₀,rfl,hc⟩ := hp
  obtain ⟨_,_,_,_,hs',-,h₀',he,hc'⟩ := hp'
  exact hc.output_unique hc' hh hd hs hs' h₀ h₀' he.symm

end CriticalAMO.Monodromy
