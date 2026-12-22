module

public import AA_PassageGrid
public import AA_OrdinaryLocal
import Mathlib.Tactic.Linarith

/-! # Local injectivity of the ordinary passage on the oriented torus

A nearby pair of signed outputs cannot have opposite phases or a
coupling product of -1. Hence translations identify only the identical
nearby output representative. The flip covariance eliminates the last
possible ambiguity when recovering the input.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Filter Set Monodromy LabelLattice PlaneWind
open Winding.Decode (pos flip coord_eq_iff translate_cases pos_cont)
open scoped Topology

variable {h : ℝ} {p p' q q' : Point} {x y : P} {F : P → P}

theorem phase_not_neg (p : Point) : p.s ≠ -p.s := by
  have hn := norm_ne_zero_iff.mp (p.phase_unit.trans_ne one_ne_zero)
  intro he
  apply hn
  have hm : p.s + p.s = 0 := add_eq_zero_iff_eq_neg.mpr he
  rw [← two_mul] at hm
  exact (mul_eq_zero.mp hm).resolve_left two_ne_zero

theorem Passage.input_unique (a : Passage h p q) (b : Passage h p' q)
    (hh : 0 < h) (hd : Gauss.SmallDivisor h) : p = p' := by
  rcases coord_eq_iff.mp ((a.graph hh hd).input_unique (b.graph hh hd) hh) with ht|ht
  · exact ht
  rw [ht] at a
  have he := a.unique (b.flip hh hd) hh hd
  exact (phase_not_neg q (congrArg Point.s he)).elim

private theorem same_rep (he : translateEq (pos h p) (pos h p'))
    (hs : p.s ≠ -p'.s) (hk : p.k*p'.k ≠ -1) : p = p' := by
  rcases translate_cases he with rfl|rfl|⟨hn,rfl|rfl⟩
  · rfl
  · exact (hs (neg_neg _).symm).elim
  · exact (hk (show p.k * (-p.k⁻¹) = -1 by rw [mul_neg,mul_inv_cancel₀ hn])).elim
  exact (hk (show p.k * (-p.k⁻¹) = -1 by rw [mul_neg,mul_inv_cancel₀ hn])).elim

theorem pos_local (h : ℝ) (q : Point) :
    ∃ s ∈ 𝓝 q, ∀ u ∈ s, ∀ v ∈ s, translateEq (pos h u) (pos h v) → u = v := by
  have hs : Continuous fun z : Point × Point => z.1.s + z.2.s :=
    (isom.continuous.snd.fst.comp continuous_fst).add
      (isom.continuous.snd.fst.comp continuous_snd)
  have hk : Continuous fun z : Point × Point => z.1.k * z.2.k :=
    (isom.continuous.snd.snd.comp continuous_fst).mul
      (isom.continuous.snd.snd.comp continuous_snd)
  have h₁ : ∀ᶠ z : Point × Point in 𝓝 (q,q), z.1.s + z.2.s ≠ 0 :=
    hs.continuousAt.eventually_ne (mt add_eq_zero_iff_eq_neg.mp (phase_not_neg q))
  have h₂ : ∀ᶠ z : Point × Point in 𝓝 (q,q), z.1.k * z.2.k ≠ -1 :=
    hk.continuousAt.eventually_ne (show q.k*q.k ≠ -1 by nlinarith [sq_nonneg q.k])
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp (h₁.and h₂)
  refine ⟨u ∩ v,inter_mem hu hv,fun a ha b hb he => ?_⟩
  obtain ⟨ha',hb'⟩ := huv (show (a,b) ∈ u ×ˢ v from ⟨ha.1,hb.2⟩)
  exact same_rep he (mt add_eq_zero_iff_eq_neg.mpr ha') hb'

private theorem no_small_int {t : ℝ} {j : ℤ} (h : dist t (t+j) < 1) : j = 0 := by
  have hj : |(j:ℝ)| < 1 := by simpa [Real.dist_eq] using h
  have h' : |j| < 1 := by exact_mod_cast hj
  have h₀ := abs_lt.mp h'
  omega

theorem grid_local (x : P) :
    ∃ s ∈ 𝓝 x, ∀ u ∈ s, ∀ v ∈ s, translateEq u v → u = v := by
  have he : ∀ᶠ z : P × P in 𝓝 (x,x), dist z.1 z.2 < 1 :=
    continuous_dist.continuousAt.eventually_lt continuousAt_const (by simp)
  obtain ⟨u,hu,v,hv,huv⟩ := mem_nhds_prod_iff.mp he
  refine ⟨u ∩ v,inter_mem hu hv,fun a ha b hb hab => ?_⟩
  have hd : dist a b < 1 := huv (show (a,b) ∈ u ×ˢ v from ⟨ha.1,hb.2⟩)
  obtain ⟨j,rfl⟩ := hab
  rw [Prod.dist_eq,max_lt_iff] at hd
  have hj : j = 0 := Prod.ext (no_small_int hd.1) (no_small_int hd.2)
  simp [hj,embed]


theorem grid_iff : translateEq x y ↔ wrap (x+x) = wrap (y+y) := by
  rw [eq_comm,← same_iff]
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨j,by ext <;> simp [evenGrid,embed] <;> ring⟩
  rintro ⟨j,hj⟩
  refine ⟨j,Prod.ext ?_ ?_⟩
  · have he := congrArg Prod.fst hj
    simp [evenGrid,embed] at he ⊢
    linarith
  have he := congrArg Prod.snd hj
  simp [evenGrid,embed] at he ⊢
  linarith

theorem pos_double_cont (h : ℝ) :
    Continuous fun q : Point => wrap (pos h q + pos h q) := by
  have hc : Continuous fun q : Point => wrap (pos h q) :=
    pos_cont isom.continuous.fst isom.continuous.snd.fst isom.continuous.snd.snd continuous_const
  refine (hc.mul hc).congr fun q => ?_
  ext <;> simp [wrap,wave,mul_add,add_mul,Complex.exp_add]

theorem local_section
    (hs : ∀ p : Point, ∃ f : P → Point, f (pos h p) = p ∧ ContinuousAt f (pos h p) ∧
      ∀ᶠ y in 𝓝 (pos h p), same y (pos h (f y)))
    (hx : translateEq (pos h p) x) :
    ∃ f : P → Point, f x = p ∧ ContinuousAt f x ∧ ∀ᶠ y in 𝓝 x, translateEq (pos h (f y)) y := by
  obtain ⟨j,hj⟩ := hx
  obtain ⟨f,hf,hc,he⟩ := hs p
  let u (y : P) := y - embed j
  have hu : ContinuousAt u x := continuousAt_id.sub continuousAt_const
  have hv : u x = pos h p := by simp [u,hj]
  rw [← hv] at hf hc he
  refine ⟨f ∘ u,hf,hc.comp hu,?_⟩
  filter_upwards [hu.eventually he] with y hy
  exact (translateEq.of_same hy).trans ⟨j,(sub_add_cancel _ _).symm⟩

theorem local_of_section
    (hs : ∀ p : Point, ∃ f : P → Point, f (pos h p) = p ∧ ContinuousAt f (pos h p) ∧
      ∀ᶠ y in 𝓝 (pos h p), same y (pos h (f y)))
    (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (ha : ∀ p q, Passage h p q → translateEq (pos (Gauss.step h) q) (F (pos h p)))
    (hl : ∀ x j, translateEq (F x) (F (x+embed j)))
    (hx : ∃ p q, translateEq (pos h p) x ∧ Passage h p q) :
    ContinuousAt (fun y => wrap (F y + F y)) x ∧
      ∃ s ∈ 𝓝 x, InjOn (fun y => wrap (F y + F y)) s := by
  obtain ⟨p,q,hp,hq⟩ := hx
  obtain ⟨f,hf,hc,he⟩ := local_section hs hp
  obtain ⟨g,-,⟨K,S,hS,hK⟩,hg⟩ := hq.neighborhood hh hd
  rw [← hf] at hS hg
  let w := g ∘ f
  have hw : ContinuousAt w x := (hK.continuousOn.continuousAt hS).comp hc
  have hb : ∀ᶠ y in 𝓝 x, translateEq (pos h (f y)) y ∧ Passage h (f y) (w y) ∧
      translateEq (pos (Gauss.step h) (w y)) (F y) := by
    filter_upwards [he,hc.eventually hg] with y hy hy'
    refine ⟨hy,hy',(ha _ _ hy').trans ?_⟩
    obtain ⟨j,hj⟩ := hy
    have ht := hl (pos h (f y)) j
    rwa [← hj] at ht
  refine ⟨((pos_double_cont (Gauss.step h)).continuousAt.comp hw).congr
    (hb.mono fun _ h => grid_iff.mp h.2.2),?_⟩
  obtain ⟨U,hU,hj⟩ := pos_local (Gauss.step h) (w x)
  obtain ⟨V,hV,hi⟩ := grid_local x
  refine ⟨_,inter_mem (inter_mem hb (hw.preimage_mem_nhds hU)) hV,?_⟩
  intro a ua b ub hab
  obtain ⟨⟨⟨ha,ha',ha''⟩,hUa⟩,hVa⟩ := ua
  obtain ⟨⟨⟨hb,hb',hb''⟩,hUb⟩,hVb⟩ := ub
  have hw' : w a = w b := hj _ hUa _ hUb
    (ha''.trans ((grid_iff.mpr hab).trans hb''.symm))
  rw [hw'] at ha'
  have h' := ha'.input_unique hb' hh hd
  rw [h'] at ha
  exact hi _ hVa _ hVb (ha.symm.trans hb)

end CriticalAMO.Stability
