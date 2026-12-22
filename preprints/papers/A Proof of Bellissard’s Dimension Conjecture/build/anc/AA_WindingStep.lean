module

public import AA_LabelLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A one-strip proof of (W8)

The linear form Y−X/N is periodic in the horizontal variable. Its
extrema in a closed horizontal strip occur on the horizontal edges,
since the plane map is open. No auxiliary spectral leaf is needed.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Filter
open scoped Topology

variable {f : P → ℝ} {C : ℝ}

private theorem strip_max (hc : Continuous f) (ho : IsOpenMap f)
    (hp : ∀ x y (m : ℤ), f (x + m,y) = f (x,y))
    (hb : ∀ x, f (x,0) ≤ C ∧ f (x,1) ≤ C) {p : P} (hy : p.2 ∈ Icc (0:ℝ) 1) :
    f p ≤ C := by
  have hn : ((Icc (0:ℝ) 1) ×ˢ (Icc (0:ℝ) 1)).Nonempty :=
    ⟨(0,0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨⟨x,y⟩, ⟨_,hy₀,hy₁⟩, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hn hc.continuousOn
  have hglobal (q : P) (hq : q.2 ∈ Icc (0:ℝ) 1) : f q ≤ f (x,y) := by
    have h := hp (Int.fract q.1) q.2 ⌊q.1⌋
    rw [Int.fract_add_floor] at h
    change f (q.1,q.2) ≤ _
    rw [h]
    exact hmax (a := (Int.fract q.1,q.2))
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, hq⟩
  refine (hglobal p hy).trans ?_
  change 0 ≤ y at hy₀
  change y ≤ 1 at hy₁
  rcases hy₀.eq_or_lt with h|hl
  · exact h ▸ (hb x).1
  rcases hy₁.eq_or_lt with h|hr
  · exact h.symm ▸ (hb x).2
  let U : Set P := Prod.snd ⁻¹' (Ioo (0:ℝ) 1)
  have hU : U ∈ 𝓝 (x,y) := (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hl,hr⟩
  obtain ⟨ε,he,hsub⟩ := Metric.mem_nhds_iff.mp (ho.image_mem_nhds hU)
  have hball : f (x,y) + ε/2 ∈ Metric.ball (f (x,y)) ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    linarith
  obtain ⟨q,hq,heq⟩ := hsub hball
  linarith [hglobal q ⟨hq.1.le,hq.2.le⟩]

private theorem skew_open (n : ℝ) : IsOpenMap (fun z : P => z.2 - z.1 / n) := by
  intro U hU
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨⟨x,y⟩,hp,rfl⟩
  let s : ℝ → P := fun t => (x,t+x/n)
  have hs : Continuous s := continuous_const.prodMk (continuous_id.add continuous_const)
  have hmem : s (y-x/n) ∈ U := by simpa [s] using hp
  refine mem_of_superset ((hU.preimage hs).mem_nhds hmem) ?_
  intro t ht
  exact ⟨s t,ht, by simp [s]⟩

private theorem strip_abs (hc : Continuous f) (ho : IsOpenMap f)
    (hp : ∀ x y (m : ℤ), f (x + m,y) = f (x,y))
    (hb : ∀ x, |f (x,0)| ≤ C ∧ |f (x,1)| ≤ C) {p : P} (hy : p.2 ∈ Icc (0:ℝ) 1) :
    |f p| ≤ C := by
  have hup := strip_max hc ho hp (fun x =>
    ⟨(abs_le.mp (hb x).1).2, (abs_le.mp (hb x).2).2⟩) hy
  have hdn : -f p ≤ C := strip_max (f := fun z => -f z) hc.neg
    ((isOpenMap_neg ℝ).comp ho) (fun x y m => congrArg Neg.neg (hp x y m))
    (fun x => ⟨neg_le.mp (abs_le.mp (hb x).1).1, neg_le.mp (abs_le.mp (hb x).2).1⟩) hy
  exact abs_le.mpr ⟨neg_le.mp hdn,hup⟩

/-- Normalized one-step hypotheses: open map, lattice action and label
scaling (W5), bounded label errors (W4), bottom edge control (I9). -/
structure Step (F : P → P) (L M : P → ℝ) (h h' : ℝ) (N : ℕ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  range : h ∈ Ioc (0:ℝ) 1
  range' : h' ∈ Ioc (0:ℝ) 1
  digit_pos : 0 < N
  digit : h⁻¹ = (N:ℝ) + h'
  continuous : Continuous F
  openMap : IsOpenMap F
  zero : F 0 = 0
  lattice : ∀ p j, F (p + embed j) = F p + embed (step N j)
  source : ∀ p, |L p - (p.1 + h * p.2)| ≤ C
  target : ∀ p, |M p - (p.1 + h' * p.2)| ≤ C
  value : ∀ p, M (F p) = L p / h
  edge : ∀ x, |(F (x,0)).2 - x| ≤ C

variable {F : P → P} {L M : P → ℝ} {h h' : ℝ} {N : ℕ}

namespace Step

variable (H : Step F L M h h' N C)
include H

theorem n_one : 1 ≤ (N:ℝ) := by exact_mod_cast H.digit_pos

theorem product : h * (N:ℝ) + h*h' = 1 := by
  rw [← mul_add, ← H.digit, mul_inv_cancel₀ H.range.1.ne']

theorem product_bounds : h ≤ h * (N:ℝ) ∧ h * (N:ℝ) ≤ 1 ∧ 1 ≤ 2 * (h * N) := by
  have h₁ := le_mul_of_one_le_right H.range.1.le H.n_one
  have h₂ := mul_le_of_le_one_right H.range.1.le H.range'.2
  have h₃ := mul_nonneg H.range.1.le H.range'.1.le
  exact ⟨h₁, by linarith [H.product], by linarith [H.product]⟩

private theorem label_error (p : P) :
    |h * ((F p).1 + h' * (F p).2) - (p.1 + h * p.2)| ≤ h*C + C := by
  have h₀ := H.target (F p)
  rw [H.value,abs_sub_comm] at h₀
  have h₁ := mul_le_mul_of_nonneg_left h₀ H.range.1.le
  rw [← abs_of_pos H.range.1, ← abs_mul] at h₁
  rw [show h * ((F p).1 + h' * (F p).2 - L p / |h|) =
       h * ((F p).1 + h' * (F p).2) - L p by
       rw [abs_of_pos H.range.1,mul_sub,mul_div_cancel₀ _ H.range.1.ne'], abs_of_pos H.range.1] at h₁
  exact (abs_sub_le _ (L p) _).trans (add_le_add h₁ (H.source p))

private theorem skew_identity (p : P) :
    (h*N) * ((F p).2 - (F p).1 / N) =
    (F p).2 - p.1 - (h * ((F p).1 + h' * (F p).2) - (p.1 + h * p.2)) - h*p.2 := by
  have hn : (N:ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one H.n_one).ne'
  rw [mul_sub, mul_assoc h (N : ℝ) (_ / _), mul_div_cancel₀ _ hn]
  linarith only [congrArg (fun t => t * (F p).2) H.product]

private theorem bottom (x : ℝ) :
    |(F (x,0)).2 - (F (x,0)).1 / N| ≤ 5*C := by
  have hn := H.range.1.trans_le H.product_bounds.1
  apply le_of_mul_le_mul_left _ hn
  rw [← abs_of_pos hn, ← abs_mul, H.skew_identity, abs_of_pos hn]
  rw [show h * (x,(0:ℝ)).2 = 0 by simp, sub_zero]
  have he := H.label_error (x,0)
  simp only [mul_zero] at he
  refine (abs_sub _ _).trans ((add_le_add (H.edge x) he).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right H.product_bounds.1 H.nonneg,
    mul_le_mul_of_nonneg_right H.product_bounds.2.2 H.nonneg]

theorem vertical (x y : ℝ) (m : ℤ) :
    F (x,y+m) = F (x,y) + ((m:ℝ),(0:ℝ)) := by
  simpa [step,embed,Prod.mk_add_mk] using H.lattice (x,y) (0,m)

theorem horizontal (x y : ℝ) (m : ℤ) :
    F (x+m,y) = F (x,y) + ((N:ℝ)*m,(m:ℝ)) := by
  simpa [step,embed,Prod.mk_add_mk] using H.lattice (x,y) (m,0)

theorem skew_bound {p : P} (hy : p.2 ∈ Icc (0:ℝ) 1) :
    |(F p).2 - (F p).1 / N| ≤ 5*C+1 := by
  have hn := lt_of_lt_of_le zero_lt_one H.n_one
  refine strip_abs (f := fun z => (F z).2 - (F z).1 / N)
    (H.continuous.snd.sub (H.continuous.fst.div_const _))
    ((skew_open N).comp H.openMap) ?_ ?_ hy
  · intro x y m
    rw [H.horizontal]
    simp only [Prod.snd_add, Prod.fst_add, add_div, mul_div_cancel_left₀ _ hn.ne']
    ring
  intro x
  refine ⟨(H.bottom x).trans (le_add_of_nonneg_right zero_le_one),?_⟩
  have h₁ := H.vertical x 0 1
  simp only [Int.cast_one, zero_add] at h₁
  rw [h₁]
  simp only [Prod.snd_add, Prod.fst_add, add_zero, add_div, ← sub_sub]
  refine (abs_sub _ _).trans (add_le_add (H.bottom x) ?_)
  rw [abs_of_pos (by positivity)]
  exact div_le_self zero_le_one H.n_one

private theorem height_strip {p : P} (hy : p.2 ∈ Icc (0:ℝ) 1) :
    |(F p).2 - p.1| ≤ 7*C+2 := by
  have ht := mul_le_mul_of_nonneg_left (H.skew_bound hy)
    (H.range.1.trans_le H.product_bounds.1).le
  have hn := H.range.1.trans_le H.product_bounds.1
  rw [← abs_of_pos hn, ← abs_mul, H.skew_identity, abs_of_pos hn] at ht
  have hC := H.nonneg
  have hk := ht.trans (mul_le_of_le_one_left (by positivity) H.product_bounds.2.1)
  have hy₁ := mul_nonneg H.range.1.le hy.1
  have hy₂ := (mul_le_of_le_one_left hy.1 H.range.2).trans hy.2
  have he := abs_le.mp (H.label_error p)
  have hc := mul_le_of_le_one_left H.nonneg H.range.2
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp hk).1,(abs_le.mp hk).2])

theorem height (p : P) : |(F p).2 - p.1| ≤ 7*C+2 := by
  have he := H.vertical p.1 (Int.fract p.2) ⌊p.2⌋
  rw [Int.fract_add_floor] at he
  change |(F (p.1,p.2)).2 - p.1| ≤ _
  rw [he, Prod.snd_add, add_zero]
  exact H.height_strip (p := (p.1,Int.fract p.2))
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The two coordinate estimates (W8). In particular, no uniform
modulus of continuity of the family of lifts is assumed. -/
theorem w8 (p : P) :
    |(F p).2 - p.1| ≤ 7*C+2 ∧
    |(F p).1 - ((N : ℝ) * p.1 + p.2)| ≤ (9*C+2)/h := by
  refine ⟨H.height p, ?_⟩
  rw [le_div_iff₀ H.range.1, mul_comm, ← abs_of_pos H.range.1, ← abs_mul]
  have h₀ : h * ((F p).1 - ((N : ℝ) * p.1 + p.2)) =
      h * ((F p).1 + h' * (F p).2) - (p.1 + h * p.2) -
        (h*h') * ((F p).2 - p.1) := by
    linarith only [congrArg (fun t => t * p.1) H.product]
  rw [h₀]
  refine (abs_sub _ _).trans ((add_le_add (H.label_error p) ?_).trans
    (show h*C+C+(7*C+2) ≤ 9*C+2 by
      linarith [mul_le_of_le_one_left H.nonneg H.range.2]))
  rw [abs_mul, abs_of_pos (mul_pos H.range.1 H.range'.1)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right H.range.1.le H.range'.2).trans H.range.2)).trans (H.height p)

end Step

end CriticalAMO.Winding
