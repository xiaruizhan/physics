module

public import AA_PassageLocal
public import AA_PlaneRemovable
import Mathlib.Tactic.Abel

/-! # A normalized open lift across the integer grid

Local injectivity of the torus-valued map is required only off the
grid. At a grid point, the lift has an isolated fiber and openness
follows from the punctured-disk argument.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO
open Set Filter Metric LabelLattice PlaneWind
open scoped Topology

namespace PlaneWind

variable {x y : P}

theorem translateEq.neg (he : translateEq x y) : translateEq (-x) (-y) := by
  obtain ⟨j,rfl⟩ := he
  exact ⟨-j,by rw [show embed (-j) = -embed j by ext <;> simp [embed]]; abel⟩

theorem translateEq.mem_grid (he : translateEq x y) (hx : x ∈ range embed) :
    y ∈ range embed := by
  obtain ⟨j,rfl⟩ := he
  obtain ⟨k,rfl⟩ := hx
  exact ⟨k+j,by ext <;> simp [embed]⟩

theorem translateEq.mem_grid_iff (he : translateEq x y) :
    x ∈ range embed ↔ y ∈ range embed :=
  ⟨he.mem_grid,he.symm.mem_grid⟩

theorem translateEq.of_grid (hx : x ∈ range embed) (hy : y ∈ range embed) :
    translateEq x y := by
  obtain ⟨j,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  refine ⟨k-j,?_⟩
  rw [show embed (k-j) = embed k - embed j by ext <;> simp [embed]]
  abel

end PlaneWind

namespace Stability

variable {f F : P → P}

theorem open_grid (hc : Continuous F) (hg : ∀ x, x ∈ range embed ↔ F x ∈ range embed)
    (hi : ∀ x, x ∉ range embed → ∃ s ∈ 𝓝 x, InjOn F s) : IsOpenMap F := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  by_cases h : x ∈ range embed
  case neg => exact locally_open hc (hi x h) (hu.mem_nhds hx)
  obtain ⟨s,hs,hj⟩ := grid_local x
  obtain ⟨r,hr,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem (hu.mem_nhds hx) hs)
  refine mem_of_superset (fill hc hr ?_) (image_mono (hsub.trans inter_subset_left))
  intro y hy hy'
  have hn : y ∉ range embed :=
    fun h' => hy' (hj y (hsub hy).2 x (mem_of_mem_nhds hs) (.of_grid h' h))
  refine ⟨fun he => hn ((hg y).mpr ?_),hi y hn⟩
  rw [he]
  exact (hg x).mp h

theorem odd_grid (hc : Continuous F) (hz : F 0 = 0)
    (ho : ∀ x, translateEq (-(F x)) (F (-x))) : ∀ x, F (-x) = -F x := by
  have hh : Continuous (fun x => F (-x) + F x) := (hc.comp continuous_neg).add hc
  obtain ⟨j,hj⟩ := constant_lattice hh (by
    intro x
    obtain ⟨k,hk⟩ := ho x
    refine ⟨k,?_⟩
    rw [hk]
    abel)
  intro x
  have he := (hj x).trans (hj 0).symm
  rw [neg_zero,hz,zero_add] at he
  exact add_eq_zero_iff_eq_neg.mp he

theorem lift_grid
    (hz : f 0 = 0)
    (hg : ∀ x, x ∈ range embed ↔ f x ∈ range embed)
    (ho : ∀ x, translateEq (-(f x)) (f (-x)))
    (hl : ∀ x j, translateEq (f x) (f (x+embed j)))
    (hc : Continuous (fun x => wrap (f x + f x)))
    (hi : ∀ x, x ∉ range embed → ∃ s ∈ 𝓝 x, InjOn (fun y => wrap (f y + f y)) s) :
    ∃ F : P → P, Continuous F ∧ IsOpenMap F ∧ F 0 = 0 ∧
      (∀ x, F (-x) = -F x) ∧ (∀ x, translateEq (f x) (F x)) ∧
      (∀ x j, translateEq (F x) (F (x+embed j))) := by
  obtain ⟨G,hG,h₀,hg'⟩ := PlaneWind.lift (f:=fun x => f x + f x) hc
  let F (x : P) : P := ((G x).1/2,(G x).2/2)
  have hf : Continuous F := (hG.fst.div_const _).prodMk (hG.snd.div_const _)
  have hF : F 0 = 0 := by simp [F,h₀,hz]
  have he (x : P) : translateEq (f x) (F x) := by
    rw [grid_iff,show F x + F x = G x by ext <;> simp [F]]
    exact (same_iff.mp (hg' x)).symm
  refine ⟨F,hf,open_grid hf (fun x => (hg x).trans (he x).mem_grid_iff) ?_,
    hF,odd_grid hf hF ?_,he,fun x j => ((he x).symm.trans (hl x j)).trans (he _)⟩
  · intro x hx
    obtain ⟨s,hs,hs'⟩ := hi x hx
    refine ⟨s,hs,fun y hy z hz hyz => hs' hy hz ?_⟩
    exact grid_iff.mp ((he y).trans (by rw [hyz]; exact (he z).symm))
  intro x
  exact ((he x).neg.symm.trans (ho x)).trans (he (-x))

end Stability
end CriticalAMO
