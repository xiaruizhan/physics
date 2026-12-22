module

public import AA_ChartAntiSwitch

/-! # U47 including both exceptional Harper lines -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open SmoothCylinder ChartTransition
open scoped Matrix.Norms.Elementwise

/-- The sign-adjusted reciprocal on intrinsic output coordinates.
The phase is exp(πi/h), including the sign from the integer part. -/
def reciprocalPoint (h : ℝ) : ChartPoint → ChartPoint
  | .inl q => if q.1 = 0 then .inr q.2 else .inl (change (half h 1) q)
  | .inr E => .inl (0,E)

namespace ChartGraph

variable {h E E' : ℝ} {p q : ℂ × ℝ} {x y : ChartPoint}

theorem harper_switch (hp : ChartGraph h p (.inr E))
    (hp' : ChartGraph h (-p) (.inl q)) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    q = (0,E) := by
  obtain ⟨_,_,_,c,hs,-,h₀,rfl,hc⟩ := hp
  obtain ⟨_,_,_,d,hs',-,h₀',he,hc'⟩ := hp'
  obtain ⟨_,_,a⟩ := ChartChoice.signed c d hd hs hs' h₀ h₀' he.symm
  obtain ⟨-,_,_,ha,v⟩ := hc
  obtain ⟨_,_,_,_,_,hw,u,rfl⟩ := hc'
  exact a.anti_ordinary hh ha v hw u

theorem no_double_complement (hp : ChartGraph h p (.inr E))
    (hp' : ChartGraph h (-p) (.inr E')) (hh : 0 < h) (hd : Gauss.SmallDivisor h) : False := by
  obtain ⟨_,_,_,c,hs,-,h₀,rfl,hc⟩ := hp
  obtain ⟨_,_,_,d,hs',-,h₀',he,hc'⟩ := hp'
  obtain ⟨_,_,a⟩ := ChartChoice.signed c d hd hs hs' h₀ h₀' he.symm
  obtain ⟨-,_,_,ha,v⟩ := hc
  obtain ⟨-,_,_,hb,u⟩ := hc'
  exact a.anti_impossible hh ha hb v u

theorem sign_switch (hp : ChartGraph h p x) (hp' : ChartGraph h (-p) y)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : y = reciprocalPoint h x := by
  cases x <;> cases y
  · obtain ⟨hn,he⟩ := hp.reciprocal_change hp' hh hd
    rw [reciprocalPoint,ite_eq_right hn,he]
  · have he := hp'.harper_switch (by rw [neg_neg]; exact hp) hh hd
    simp [reciprocalPoint,he]
  · rw [hp.harper_switch hp' hh hd,reciprocalPoint]
  · exact (hp.no_double_complement hp' hh hd).elim

theorem sign (hp : ChartGraph h p x) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    ChartGraph h (-p) (reciprocalPoint h x) := by
  obtain ⟨e,s,k,_,hs,he,h₀,rfl,-⟩ := id hp
  obtain ⟨y,hy⟩ : ∃ y, ChartGraph h (-(s*(Complex.I*k),e)) y := by
    by_cases hk : k = 0
    · subst k
      simpa using exists_of_parameters (e := -e) (k := 0) (s := -1) hh hd
        (by simp) (by simp [RealUpper.Surface]) (fun _ => rfl)
    have he' : RealUpper.Surface (-e) (-s) k := by simpa [RealUpper.Surface] using he
    simpa [neg_mul] using exists_of_parameters hh hd (s := -s)
      (by simp [hs]) he' (fun h => (hk h).elim)
  rw [← hp.sign_switch hy hh hd]
  exact hy

theorem reciprocal_twice (hp : ChartGraph h p x) (hh : 0 < h) (hd : Gauss.SmallDivisor h) :
    reciprocalPoint h (reciprocalPoint h x) = x := by
  exact ((hp.sign hh hd).sign_switch (by rw [neg_neg]; exact hp) hh hd).symm

end ChartGraph
end CriticalAMO.Monodromy
