module

public import AA_PlaneWind
public import AA_LabelLattice
import Mathlib.Analysis.Convex.Contractible

/-! # Lifting coordinates with period two, normalized at the origin -/

@[expose] public section
noncomputable section
namespace CriticalAMO.PlaneWind
open Complex Set LabelLattice
open scoped Topology Real

def wave (x : ℝ) := Complex.exp ((π*x : ℝ)*I)
@[fun_prop] theorem wave_cont : Continuous wave := by unfold wave; fun_prop

theorem wave_eq {x y : ℝ} : wave x = wave y ↔ ∃ n : ℤ, x = y + 2*n := by
  rw [wave,wave,exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n,hn⟩
    have ht := congrArg Complex.im hn
    simp at ht
    exact ⟨n, mul_left_cancel₀ Real.pi_pos.ne' (by linarith only [ht])⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by push_cast; ring⟩

theorem lift_wave {f : P → ℝ} (hc : Continuous (wave ∘ f)) :
    ∃ g : P → ℝ, Continuous g ∧ g 0 = f 0 ∧ ∀ p, wave (g p) = wave (f p) := by
  have h : IsSimplyConnected (univ : Set P) := by
    let := (convex_univ (𝕜 := ℝ) (E := P)).contractibleSpace Set.univ_nonempty
    exact inferInstanceAs (SimplyConnectedSpace (univ : Set P))
  obtain ⟨L,hL',he'⟩ := Complex.exists_continuousOn_eqOn_exp_comp h isOpen_univ
    hc.continuousOn (by rintro ⟨x,-,hx⟩; exact exp_ne_zero _ hx)
  have hL := continuousOn_univ.mp hL'
  have he (p : P) : exp (L p) = wave (f p) := he' (mem_univ _)
  let g (p : P) := (L p).im/π
  have hg : Continuous g := by unfold g; fun_prop
  have hw (p : P) : wave (g p) = wave (f p) := by
    obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (he p)
    have ht := congrArg Complex.im hn
    simp at ht
    refine wave_eq.mpr ⟨n,?_⟩
    unfold g
    rw [div_eq_iff Real.pi_pos.ne']
    linarith only [ht]
  obtain ⟨n,hn⟩ := wave_eq.mp (hw 0)
  refine ⟨fun p => g p - 2*n,hg.sub continuous_const,by linarith,fun p => ?_⟩
  rw [← hw p]
  exact wave_eq.mpr ⟨-n,by push_cast; ring⟩

def evenGrid (j : Z) := embed (2*j)

def same (x y : P) : Prop := ∃ j : Z, x = y + evenGrid j

def wrap (x : P) := (wave x.1,wave x.2)

theorem same_iff {x y : P} : same x y ↔ wrap x = wrap y := by
  rw [wrap,wrap,Prod.mk.injEq,wave_eq,wave_eq]
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    exact ⟨⟨a,by simp [evenGrid,embed]⟩,⟨b,by simp [evenGrid,embed]⟩⟩
  rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  exact ⟨(a,b),Prod.ext (by simpa [evenGrid,embed] using ha)
    (by simpa [evenGrid,embed] using hb)⟩

theorem lift {f : P → P} (hc : Continuous (wrap ∘ f)) :
    ∃ g : P → P, Continuous g ∧ g 0 = f 0 ∧ ∀ p, same (g p) (f p) := by
  obtain ⟨s,cs,hs,hs'⟩ := lift_wave (f := fun x => (f x).1) hc.fst
  obtain ⟨t,ct,ht,ht'⟩ := lift_wave (f := fun x => (f x).2) hc.snd
  exact ⟨fun x => (s x,t x),cs.prodMk ct,Prod.ext hs ht,fun p =>
    same_iff.mpr (Prod.ext (hs' p) (ht' p))⟩

@[fun_prop] theorem wrap_cont : Continuous wrap := by unfold wrap; fun_prop

/-- A local representative suffices; the choice of each such representative may
be discontinuous as a function of the patch. -/
theorem lift_local {f : P → P} (hc : ∀ x, ∃ g : P → P, ContinuousAt g x ∧
    ∀ᶠ y in 𝓝 x, same (g y) (f y)) :
    ∃ g : P → P, Continuous g ∧ g 0 = f 0 ∧ ∀ p, same (g p) (f p) := by
  apply lift
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g,hg,he⟩ := hc x
  apply (wrap_cont.continuousAt.comp (f := g) hg).congr
  exact he.mono fun _ h => same_iff.mp h

theorem lift_open {f : P → P} (hc : ∀ x, ∃ g : P → P, ContinuousAt g x ∧
    ∀ᶠ y in 𝓝 x, same (g y) (f y))
    (hi : ∀ x, ∃ s ∈ 𝓝 x, InjOn (wrap ∘ f) s) :
    ∃ g : P → P, Continuous g ∧ IsOpenMap g ∧ g 0 = f 0 ∧ ∀ p, same (g p) (f p) := by
  obtain ⟨g,hg,hg₀,he⟩ := lift_local hc
  refine ⟨g,hg,open_of_local hg ?_,hg₀,he⟩
  intro x
  obtain ⟨s,hs,hj⟩ := hi x
  refine ⟨s,hs,fun a ha b hb hab => hj ha hb ?_⟩
  exact (same_iff.mp (he a)).symm.trans ((congrArg wrap hab).trans (same_iff.mp (he b)))

end CriticalAMO.PlaneWind
