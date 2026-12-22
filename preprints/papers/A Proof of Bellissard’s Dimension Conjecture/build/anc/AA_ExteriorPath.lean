module

public import AA_EnergyChart
public import AA_WindowR8
public import AA_ExteriorCone

/-! # Constant-energy paths for the exterior barrier

Use the representative with nonpositive real part of s; the end
k = 0 is then exactly the normalized Harper representative.
There is no strict chart inequality at an endpoint of the path.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open RealUpper RotationJet.Energy
open Complex (I)
open scoped Topology

variable {p : Point} {k e t : ℝ}

theorem phase_im (p : Point) : r p.e p.k = p.s.im := by
  have he := AntiDecay.surface_im p.phase_unit p.surface
  rw [r,div_eq_iff (by positivity)]
  linarith

theorem shrink (hk : |k| ≤ 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |r e (t*k)| ≤ |r e k| := by
  have hb : k^2 ≤ 1 := by nlinarith [sq_abs k,abs_nonneg k]
  have h₀ : 0 ≤ t := ht.1
  have h₁ : t ≤ 1 := ht.2
  let c := t*(1+k^2)/(1+(t*k)^2)
  have hc : 0 ≤ c := by unfold c; positivity
  have hd : c ≤ 1 := by
    unfold c
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁)
      (sub_nonneg.mpr ((mul_le_of_le_one_left (sq_nonneg k) h₁).trans hb))]
  have he : r e (t*k) = r e k * c := by
    unfold c r
    field_simp
  rw [he,abs_mul,abs_of_nonneg hc]
  exact mul_le_of_le_one_right (abs_nonneg _) hd

theorem shrink_sq (hk : |p.k| ≤ 1) (t : unitInterval) :
    r p.e (t*p.k)^2 ≤ 1 := by
  have hu := Complex.abs_im_le_norm p.s
  rw [p.phase_unit,← phase_im] at hu
  have hb := (shrink (e := p.e) hk t.property).trans hu
  nlinarith [sq_abs (r p.e (t*p.k)),abs_nonneg (r p.e (t*p.k))]

theorem end_phase (hp : p.s.re ≤ 0) : phase (-1) p.e p.k = p.s := by
  have he : p.s.re^2 + p.s.im^2 = 1 := by
    have hn : ‖p.s‖^2 = 1 := by rw [p.phase_unit,one_pow]
    simpa only [Complex.sq_norm,Complex.normSq_apply,← pow_two] using hn
  rw [phase,phase_im,show 1-p.s.im^2 = p.s.re^2 by linarith,Real.sqrt_sq_eq_abs,
    abs_of_nonpos hp]
  apply Complex.ext <;> simp

def arc (p : Point) (hk : |p.k| ≤ 1) (t : unitInterval) : Point where
  e := p.e
  s := phase (-1) p.e (t*p.k)
  k := t*p.k
  phase_unit := (surface (ε := -1) (by norm_num) (shrink_sq hk t)).1
  surface := (surface (ε := -1) (by norm_num) (shrink_sq hk t)).2

theorem phase_zero (e : ℝ) : phase (-1) e 0 = -1 := by simp [phase,r]

theorem arc_norm (hk : |p.k| ≤ 1) (t : unitInterval) :
    |(arc p hk t).k| ≤ 1 := by
  change |(t:ℝ)*p.k| ≤ 1
  rw [abs_mul,abs_of_nonneg t.property.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans hk

theorem arc_normal (hk : |p.k| ≤ 1) (t : unitInterval) :
    (arc p hk t).k = 0 → (arc p hk t).s = -1 := by
  change (t:ℝ)*p.k = 0 → phase (-1) p.e (t*p.k) = -1
  exact fun he => by rw [he,phase_zero]

theorem arc_start (hk : |p.k| ≤ 1) : arc p hk 0 = harper p.e := by
  simp [arc,harper,phase_zero]

theorem arc_end (hk : |p.k| ≤ 1) (hp : p.s.re ≤ 0) : arc p hk 1 = p := by
  simp [arc,end_phase hp]

theorem arc_cont (hk : |p.k| ≤ 1) :
    Continuous (fun t : unitInterval => (arc p hk t).params) := by
  have hs : Continuous (fun t : unitInterval => phase (-1) p.e (t*p.k)) :=
    (ct_s (-1)).comp (show Continuous (fun t : unitInterval => (p.e,(t:ℝ)*p.k)) by fun_prop)
  simp only [Point.params,arc,AntiDecay.complexify]
  fun_prop

theorem choose_rep (hk : |p.k| ≤ 1) :
    ∃ q : Point, |q.k| ≤ 1 ∧ q.s.re ≤ 0 ∧ q.e = p.e ∧
      q.s*(I*q.k) = p.s*(I*p.k) := by
  rcases le_total p.s.re 0 with hs|hs
  · exact ⟨p,hk,hs,rfl,rfl⟩
  have he : Surface p.e (-p.s) (-p.k) := by
    simpa [Surface] using p.surface
  exact ⟨⟨p.e,-p.s,-p.k,by simp [p.phase_unit],he⟩,by simpa,
    by simp [hs],rfl,by simp⟩

/-- Intermediate value alone suffices: an output at height one
would already be on the side handled by the cone estimate. -/
theorem small_arc {h η : ℝ} {q : unitInterval → Point}
    (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hs : 4*‖Cohomology.rotation h - 1‖ ≤ η) (hd : Gauss.SmallDivisor h)
    (hh : 0 < h) (hh' : h ≤ 1/32)
    (H : ∀ t, Step h (arc p hk t).matrix (q t).matrix)
    (hc : Continuous (fun t => (q t).k^2)) (h₀ : (q 0).k^2 ≤ 1) :
    (q 1).k^2 ≤ Real.exp (-(1/(4*h))) := by
  by_cases hb : |(q 1).k| ≤ 1
  · exact small (arc_norm hk 1) he hs hd hh hh' hb (H 1)
  have hu : 1 ≤ (q 1).k^2 := by nlinarith [sq_abs (q 1).k]
  obtain ⟨t,-,ht⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ (0:unitInterval))
    (Set.mem_univ 1) hc.continuousOn (show (1:ℝ) ∈ Set.Icc _ _ from ⟨h₀,hu⟩)
  have hl : |(q t).k| ≤ 1 := by nlinarith [sq_abs (q t).k]
  have hm := small (arc_norm hk t) he hs hd hh hh' hl (H t)
  have hv : Real.exp (-(1/(4*h))) < 1 := Real.exp_lt_one_iff.mpr
    (neg_lt_zero.mpr (by positivity))
  exact ((hm.trans_lt hv).ne ht).elim

end CriticalAMO.Monodromy.Exterior
