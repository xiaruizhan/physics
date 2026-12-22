module

public import AA_LabelRigidity
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Group.Uniform
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer action, lift separation and labels of lattice words

The geometric input to the lattice law is only pointwise equality up to
an integral shift and possibly a reflection. We do not assume continuous
choices of shifts or signs. The word bounds use the additional vertical
deviation in (W8), which does not follow from (W4) alone.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.LabelLattice
open Set Function

abbrev P := ℝ × ℝ
abbrev Z := ℤ × ℤ

def embed (j : Z) : P := (j.1, j.2)
def weight (h : ℝ) (j : Z) : ℝ := j.1 + h * j.2
def step (a : ℤ) (j : Z) : Z := (a * j.1 + j.2, j.1)

/-- The positive-label version of (W4). -/
def Shift (L : P → ℝ) (h : ℝ) : Prop :=
  ∀ p j, L (p + embed j) = L p + weight h j

/-- The two possible pointwise lifts of the symmetry in the sphere quotient. -/
def Deck (F : P → P) : Prop :=
  ∀ p j, ∃ z, F (p + embed j) = F p + embed z ∨ F (p + embed j) = -F p + embed z

variable {F : P → P} {L M : P → ℝ} {h h' c : ℝ} {a : ℤ}

private theorem shift_int {f : ℝ → ℝ} (hf : ∀ x, f (x+1) = f x + c) (x : ℝ) (m : ℤ) :
    f (x + m) = f x + c * m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, hf, ih]
    ring
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc]
    have he := hf (x + ((-(n : ℤ) : ℤ) : ℝ) - 1)
    rw [sub_add_cancel, ih] at he
    linarith

/-- It suffices to verify the two unit translations in (W4). -/
theorem shift_of_unit (hx : ∀ x y, L (x+1, y) = L (x, y) + 1)
    (hy : ∀ x y, L (x, y+1) = L (x, y) + h) : Shift L h := by
  rintro ⟨x, y⟩ ⟨m, n⟩
  have ha := shift_int (f := fun t => L (t, y)) (fun t => hx t y) x m
  have hb := shift_int (f := fun t => L (x + m, t)) (hy (x + m)) y n
  change L (x + m, y + n) = L (x, y) + ((m : ℝ) + h * n)
  rw [hb, ha, one_mul, add_assoc]

private theorem isClosed_lattice : IsClosed (range embed) := by
  change IsClosed (range (Prod.map ((↑) : ℤ → ℝ) ((↑) : ℤ → ℝ)))
  rw [range_prodMap]
  exact Real.isClosed_range_intCast.prod Real.isClosed_range_intCast

private theorem lattice_constant {G : P → P} (hc : Continuous G)
    (hr : ∀ p, G p ∈ range embed) : ∃ z, ∀ p, G p = embed z := by
  obtain ⟨z, hz⟩ := hr 0
  refine ⟨z, fun p => ?_⟩
  rw [hz]
  exact (countable_range embed).isTotallyDisconnected _
    (show G '' univ ⊆ range embed from image_subset_iff.mpr fun x _ => hr x)
    (isPreconnected_univ.image G hc.continuousOn)
    (mem_image_of_mem G (mem_univ p)) (mem_image_of_mem G (mem_univ 0))

private theorem plane_closed_cover {U V : Set P} (hu : IsClosed U) (hv : IsClosed V)
    (hc : (U ∩ V).Countable) (hs : ∀ p, p ∈ U ∨ p ∈ V) :
    (∀ p, p ∈ U) ∨ (∀ p, p ∈ V) := by
  have hr : 1 < Module.rank ℝ P :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [P, Module.finrank_prod])
  have hconn := (hc.isConnected_compl_of_one_lt_rank hr).isPreconnected
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn U V hu hv
      (fun p _ => hs p) (compl_inter_self _) with h | h
  · exact Or.inl fun p => by
      by_contra hp
      exact hp (h fun h' => hp h'.1)
  · exact Or.inr fun p => by
      by_contra hp
      exact hp (h fun h' => hp h'.2)

/-- A continuous injective lift with pointwise deck ambiguity carries
each integral translation to an integral translation, not a reflection. -/
theorem Deck.translation (hd : Deck F) (hf : Continuous F) (hi : Injective F)
    (j : Z) : ∃ z, ∀ p, F (p + embed j) = F p + embed z := by
  let T := fun p => F (p + embed j)
  let U := (fun p => T p - F p) ⁻¹' range embed
  let V := (fun p => T p + F p) ⁻¹' range embed
  have ht : Continuous T := hf.comp (continuous_id.add continuous_const)
  have hu : IsClosed U := isClosed_lattice.preimage (ht.sub hf)
  have hv : IsClosed V := isClosed_lattice.preimage (ht.add hf)
  have hc : (U ∩ V).Countable := by
    have h2 : Injective (fun p => F p + F p) := by
      intro x y he
      apply hi
      apply Prod.ext
      · have := congrArg Prod.fst he
        simp only [Prod.fst_add] at this
        linarith
      · have := congrArg Prod.snd he
        simp only [Prod.snd_add] at this
        linarith
    apply ((countable_range embed).preimage h2).mono
    rintro p ⟨⟨z, hz⟩, ⟨w, hw⟩⟩
    refine ⟨w - z, ?_⟩
    rw [show embed (w - z) = embed w - embed z by ext <;> simp [embed], hw, hz]
    change T p + F p - (T p - F p) = F p + F p
    abel
  have hs : ∀ p, p ∈ U ∨ p ∈ V := by
    intro p
    obtain ⟨z, hp | hp⟩ := hd p j
    · exact Or.inl ⟨z, ((sub_eq_iff_eq_add').mpr hp).symm⟩
    · exact Or.inr ⟨z, by change embed z = F (p + embed j) + F p; rw [hp]; abel⟩
  rcases plane_closed_cover hu hv hc hs with h | h
  · obtain ⟨z, hz⟩ := lattice_constant (ht.sub hf) h
    exact ⟨z, fun p => sub_eq_iff_eq_add'.mp (hz p)⟩
  · obtain ⟨z, hz⟩ := lattice_constant (ht.add hf) h
    have he : F ((0 + embed j) + embed j) = F 0 := by
      apply add_right_cancel (b := F (0 + embed j))
      exact (hz (0 + embed j)).trans ((hz 0).symm.trans (add_comm _ _))
    have hzero := hi he
    rw [zero_add] at hzero
    have hj : embed j = 0 := Prod.ext
      (add_self_eq_zero.mp (congrArg Prod.fst hzero))
      (add_self_eq_zero.mp (congrArg Prod.snd hzero))
    exact ⟨0, fun p => by rw [hj, add_zero]; simp [embed]⟩

theorem weight_injective (hi : Irrational h) : Injective (weight h) := by
  rintro ⟨m, n⟩ ⟨p, q⟩ he
  simp only [weight] at he
  have hn : n = q := by
    by_contra hn
    apply hi.ne_rational (p - m) (n - q)
    apply (eq_div_iff (by exact_mod_cast sub_ne_zero.mpr hn : ((n - q : ℤ) : ℝ) ≠ 0)).mpr
    push_cast
    linarith
  subst q
  exact Prod.ext (Int.cast_inj.mp (add_right_cancel he)) rfl

theorem weight_step (hh : h ≠ 0) (ha : h⁻¹ = a + h') (j : Z) :
    weight h' (step a j) = weight h j / h := by
  simp only [weight, step, Int.cast_add, Int.cast_mul]
  rw [add_div, mul_div_cancel_left₀ _ hh, div_eq_mul_inv, ha]
  ring

/-- The integer matrix in (W5). A common additive bias in the
label law is harmless. -/
theorem lattice_law (hd : Deck F) (hf : Continuous F) (hi : Injective F)
    (hL : Shift L h) (hM : Shift M h') (hh : h ≠ 0)
    (ha : h⁻¹ = a + h') (hirr : Irrational h')
    (hr : ∀ p, M (F p) = L p / h + c) (p : P) (j : Z) :
    F (p + embed j) = F p + embed (step a j) := by
  obtain ⟨z, hz⟩ := hd.translation hf hi j
  have he := hr (p + embed j)
  rw [hz, hM, hr, hL, add_div] at he
  have hstep : z = step a j := by
    apply weight_injective hirr
    rw [weight_step hh ha]
    linarith
  rw [hz, hstep]

theorem Deck.neg (hd : Deck F) : Deck (fun p => -F p) := by
  intro p j
  obtain ⟨z, hz⟩ := hd p j
  refine ⟨-z, ?_⟩
  have hn : embed (-z) = -embed z := by ext <;> simp [embed]
  dsimp only
  rcases hz with he | he
  · left
    rw [he, hn]
    abel
  · right
    rw [he, hn]
    abel

/-- Both parts of (W5) for the same globally chosen lift. -/
theorem exists_lattice_lift (F : P ≃ₜ P) (hd : Deck F)
    (hL : Shift L h) (hM : Shift M h') (hcL : Continuous L) (hcM : Continuous M)
    {C K : ℝ} (hb : ∀ p, |L p - (p.1 + h * p.2)| ≤ C)
    (hb' : ∀ p, |M p - (p.1 + h' * p.2)| ≤ K)
    (hm : ∀ y, Monotone (fun x => L (x, y)))
    (hm' : ∀ y, Monotone (fun x => M (x, y)))
    (hh : 0 < h) (ha : h⁻¹ = a + h') (hirr : Irrational h')
    (hL0 : L 0 = 0) (hM0 : M (F 0) = 0) (hodd : ∀ p, M (-p) = -M p)
    (hR : ∀ p, ∃ m n : ℤ, M (F p) - L p / h = m + h' * n ∨
      M (F p) + L p / h = m + h' * n) :
    ∃ G : P ≃ₜ P, (G = F ∨ ∀ p, G p = -F p) ∧
      (∀ p, M (G p) = L p / h) ∧
      (∀ p j, G (p + embed j) = G p + embed (step a j)) := by
  have apply_law (G : P ≃ₜ P) (hg : Deck G) (he : ∀ p, M (G p) = L p / h) :=
    lattice_law hg G.continuous G.injective hL hM hh.ne' ha hirr
      (c := 0) (fun p => (he p).trans (add_zero _).symm)
  rcases LabelRigidity.plane_normalized F hcL hcM hb hb' hm hm' hh hL0 hM0 hodd hR
    with he | he
  · exact ⟨F, Or.inl rfl, he, apply_law F hd he⟩
  · let G := F.trans (Homeomorph.neg P)
    exact ⟨G, Or.inr fun _ => rfl, he, apply_law G hd.neg he⟩

/-- The half-open label/height rectangle of (E1). -/
def InBox (L : P → ℝ) (u v : ℝ) (p : P) : Prop :=
  L p ∈ Ico u (u + 1) ∧ p.2 ∈ Ico v (v + 1)

/-- Subtract the vertical integer first, then adjust the horizontal label. -/
def code (h : ℝ) (L : P → ℝ) (u v : ℝ) (p : P) : Z :=
  let l := ⌊p.2 - v⌋
  (⌊L p - h * l - u⌋, l)

variable {u v C K : ℝ} {p q : P} {j : Z}

/-- Existence and uniqueness of the normalizing integer, including cuts. -/
theorem Shift.inBox_iff (hL : Shift L h) :
    InBox L u v (p - embed j) ↔ j = code h L u v p := by
  have hx : L (p - embed j) = L p - weight h j := by
    have he := hL (p - embed j) j
    rw [sub_add_cancel] at he
    exact (eq_sub_iff_add_eq).mpr he.symm
  have he : j = code h L u v p ↔
      ⌊p.2 - v⌋ = j.2 ∧ ⌊L p - h * (j.2 : ℝ) - u⌋ = j.1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨hl, hm⟩
      simp only [code, hl, hm]
  rw [he, Int.floor_eq_iff, Int.floor_eq_iff]
  unfold InBox
  rw [hx, weight, Prod.snd_sub, show (embed j).2 = (j.2 : ℝ) from rfl]
  simp only [mem_Ico]
  constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Consecutive representative shifts determine the observed symbol:
the formula used for past-word counting in LeafEntropy §4.1. -/
theorem code_of_representatives (hM : Shift M h') {z z' : Z}
    (he : ∀ p k, F (p + embed k) = F p + embed (step a k))
    (hq : InBox M u v q) (hF : F (p + embed z) = q + embed z') :
    code h' M u v (F p) = z' - step a z := by
  rw [he] at hF
  have hsub : embed (z' - step a z) = embed z' - embed (step a z) := by
    ext <;> simp [embed]
  have hp : F p - embed (z' - step a z) = q := by
    rw [hsub, sub_sub_eq_add_sub, hF, add_sub_cancel_right]
  exact ((hM.inBox_iff).mp (hp.symm ▸ hq : InBox M u v (F p - embed (z' - step a z)))).symm

/-- One-step label recurrence and code bounds (E2). The constants are
uniform in the two cuts. Only the vertical component of (W8) is used. -/
theorem code_bounds (hM : Shift M h') (hh : h ∈ Icc (0 : ℝ) 1)
    (hh' : h' ∈ Icc (0 : ℝ) 1) (ha : h⁻¹ = a + h')
    (hu : u ∈ Ico (0 : ℝ) 1) (hv : v ∈ Ico (0 : ℝ) 1)
    (hp : InBox L u v p) (hq : InBox M u v q)
    (hw : |L p - (p.1 + h * p.2)| ≤ C)
    (hy : |(F p).2 - p.1| ≤ K)
    (hr : M (F p) = L p / h) (hj : F p = q + embed j) :
    M q = L p / h - weight h' j ∧
    |(j.2 : ℝ)| ≤ C + K + 4 ∧ |(j.1 : ℝ)| ≤ C + K + 6 + 2 * |(a : ℝ)| := by
  rw [hj, hM] at hr
  refine ⟨eq_sub_iff_add_eq.mpr hr, ?_⟩
  have hpL : 0 ≤ L p := hu.1.trans hp.1.1
  have hpL' : L p ≤ 2 := by linarith only [hp.1.2, hu.2]
  have hqM : 0 ≤ M q := hu.1.trans hq.1.1
  have hqM' : M q ≤ 2 := by linarith only [hq.1.2, hu.2]
  have hpy : 0 ≤ p.2 := hv.1.trans hp.2.1
  have hpy' : p.2 ≤ 2 := by linarith only [hp.2.2, hv.2]
  have hqy : 0 ≤ q.2 := hv.1.trans hq.2.1
  have hqy' : q.2 ≤ 2 := by linarith only [hq.2.2, hv.2]
  have hyy : h * p.2 ≤ 2 := (mul_le_of_le_one_left hpy hh.2).trans hpy'
  have hyy' := mul_nonneg hh.1 hpy
  have hjs : (F p).2 = q.2 + (j.2 : ℝ) := congrArg Prod.snd hj
  have hl : |(j.2 : ℝ)| ≤ C + K + 4 := by
    rw [abs_le]
    constructor <;> linarith only [hjs, hqy, hqy', hpL, hpL', hyy, hyy',
      (abs_le.mp hw).1, (abs_le.mp hw).2, (abs_le.mp hy).1, (abs_le.mp hy).2]
  refine ⟨hl, ?_⟩
  have hhl : |h' * (j.2 : ℝ)| ≤ C + K + 4 := by
    rw [abs_mul, abs_of_nonneg hh'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hh'.2).trans hl
  have hd : L p / h ≤ 2 * (|(a : ℝ)| + 1) := by
    rw [div_eq_mul_inv, ha]
    exact mul_le_mul hpL' (add_le_add (le_abs_self _) hh'.2)
      (by rw [← ha]; exact inv_nonneg.mpr hh.1) (by norm_num)
  have hd' := div_nonneg hpL hh.1
  rw [weight] at hr
  rw [abs_le]
  constructor <;> linarith only [hr, hd, hd', hqM, hqM', (abs_le.mp hhl).1,
    (abs_le.mp hhl).2, abs_nonneg (a : ℝ)]

/-- The exact expansion of the label after a word of length `n`. -/
def Q (r : ℕ → ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, (r i)⁻¹

variable {r x y b : ℕ → ℝ} {n : ℕ} {A : ℕ → P → ℝ}
  {G : ℕ → P → P} {p₁ p₂ : ℕ → P} {w z : ℕ → Z}

@[simp] theorem Q_zero (r : ℕ → ℝ) : Q r 0 = 1 := by
  simp [Q]

theorem Q_succ (r : ℕ → ℝ) (n : ℕ) : Q r (n+1) = Q r n / r n := by
  simp only [Q, Finset.prod_range_succ, div_eq_mul_inv]

theorem Q_pos (hr : ∀ i, 0 < r i) (n : ℕ) : 0 < Q r n := by
  exact Finset.prod_pos fun i _ => inv_pos.mpr (hr i)

/-- The only continued-fraction inputs needed for unbounded expansion:
`0 < rᵢ ≤ 1` and `1/rᵢ ≥ 1 + rᵢ₊₁`. -/
theorem Q_unbounded (hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1)
    (ht : ∀ i, 1 + r (i+1) ≤ (r i)⁻¹) (C : ℝ) : ∃ n, C < Q r n := by
  have h2 (i : ℕ) : 2 * Q r i ≤ Q r (i + 1 + 1) := by
    rw [Q_succ, Q_succ, le_div_iff₀ (hr (i+1)).1, div_eq_mul_inv]
    have hi : 2 * r (i+1) ≤ (r i)⁻¹ := by linarith only [ht i, (hr (i+1)).2]
    have he := mul_le_mul_of_nonneg_left hi (Q_pos (fun j => (hr j).1) i).le
    linarith only [he]
  have hg (m : ℕ) : (m : ℝ) + 1 ≤ Q r (2 * m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Nat.cast_succ]
      linarith only [ih, h2 (2*m), Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨m, hm⟩ := exists_nat_gt C
  exact ⟨2 * m, by linarith only [hm, hg m]⟩

/-- This applies both before reduction and along a common code prefix. -/
theorem label_difference (hs : ∀ i < n, x (i+1) - y (i+1) = (x i - y i) / r i) :
    x n - y n = Q r n * (x 0 - y 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [hs n (Nat.lt_succ_self n), ih (fun i hi => hs i (Nat.lt_succ_of_lt hi)), Q_succ]
    simp only [div_eq_mul_inv]
    ring

/-- Exact separation on the unreduced plane, allowing time-dependent biases. -/
theorem lift_separation
    (hs : ∀ i p, A (i+1) (G i p) = A i p / r i + b i)
    (hp : ∀ i, p₁ (i+1) = G i (p₁ i)) (hq : ∀ i, p₂ (i+1) = G i (p₂ i)) (n : ℕ) :
    A n (p₁ n) - A n (p₂ n) = Q r n * (A 0 (p₁ 0) - A 0 (p₂ 0)) := by
  apply label_difference (x := fun i => A i (p₁ i)) (y := fun i => A i (p₂ i))
  intro i _
  rw [hp, hq, hs, hs, sub_div]
  abel

/-- The constant-label conclusion for bounded lift separation (H24, §9.2).
The bounds must hold for actual lifts, not merely modulo the lattice. -/
theorem same_label_of_bounded_lifts
    (hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1) (ht : ∀ i, 1 + r (i+1) ≤ (r i)⁻¹)
    (hw : ∀ i p, |A i p - (p.1 + r i * p.2)| ≤ C)
    (hs : ∀ i p, A (i+1) (G i p) = A i p / r i + b i)
    (hp : ∀ i, p₁ (i+1) = G i (p₁ i)) (hq : ∀ i, p₂ (i+1) = G i (p₂ i))
    (hb : ∀ i, |(p₁ i).1 - (p₂ i).1| ≤ K ∧ |(p₁ i).2 - (p₂ i).2| ≤ K) :
    A 0 (p₁ 0) = A 0 (p₂ 0) := by
  by_contra hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨i, hi⟩ := Q_unbounded hr ht (2 * (C + K) / |A 0 (p₁ 0) - A 0 (p₂ 0)|)
  have hdy : |r i * ((p₁ i).2 - (p₂ i).2)| ≤ K := by
    rw [abs_mul, abs_of_pos (hr i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hr i).2).trans (hb i).2
  have hup : |A i (p₁ i) - A i (p₂ i)| ≤ 2 * (C + K) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hw i (p₁ i))
    obtain ⟨h₃, h₄⟩ := abs_le.mp (hw i (p₂ i))
    obtain ⟨h₅, h₆⟩ := abs_le.mp (hb i).1
    obtain ⟨h₇, h₈⟩ := abs_le.mp hdy
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈]
  rw [lift_separation hs hp hq, abs_mul, abs_of_pos (Q_pos (fun j => (hr j).1) i)] at hup
  exact (not_lt.mpr hup) ((div_lt_iff₀ hd).mp hi)

/-- On a connected arc, proximity modulo the integers implies proximity
of the actual lift, provided the whole arc stays within half a period. -/
theorem arc_no_jump {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    {o t : X} (hc : IsPreconnected S) (ho : o ∈ S) (hf : ContinuousOn f S)
    (hK : K < 1 / 2)
    (htor : ∀ x ∈ S, ∃ m : ℤ, |f x - f o - (m : ℝ)| ≤ K) (ht : t ∈ S) :
    |f t - f o| ≤ K := by
  have hsmall (x : X) (hx : x ∈ S) (hb : |f x - f o| ≤ 1 / 2) :
      |f x - f o| ≤ K := by
    obtain ⟨m, hm⟩ := htor x hx
    have hi : |(m : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> linarith only [(abs_le.mp hm).1, (abs_le.mp hm).2,
        (abs_le.mp hb).1, (abs_le.mp hb).2, hK]
    have hmi : |m| < 1 := by exact_mod_cast hi
    rw [abs_lt] at hmi
    have h0 : m = 0 := by omega
    simpa [h0] using hm
  apply hsmall t ht
  by_contra! hlarge
  have hI : 1/2 ∈ Icc |f o - f o| |f t - f o| := by
    exact ⟨by norm_num, hlarge.le⟩
  obtain ⟨x, hx, he⟩ := hc.intermediate_value ho ht (hf.sub continuousOn_const).abs hI
  exact (hsmall x hx he.le).not_gt (hK.trans_eq he.symm)

/-- Torus closeness on a connected stable arc implies constant labels
without assuming that individual orbits have been re-centered consistently. -/
theorem same_label_on_lifted_arc {X : Type*} [TopologicalSpace X] {S : Set X}
    {W : ℕ → X → P} {o t : X}
    (hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1) (ht : ∀ i, 1 + r (i+1) ≤ (r i)⁻¹)
    (hw : ∀ i p, |A i p - (p.1 + r i * p.2)| ≤ C)
    (hs : ∀ i p, A (i+1) (G i p) = A i p / r i + b i)
    (hc : IsPreconnected S) (ho : o ∈ S) (hW : ∀ i, ContinuousOn (W i) S)
    (horb : ∀ i x, x ∈ S → W (i+1) x = G i (W i x))
    (hK : K < 1 / 2) (htor : ∀ i x, x ∈ S → ∃ j : Z,
      |(W i x).1 - (W i o).1 - (j.1 : ℝ)| ≤ K ∧
      |(W i x).2 - (W i o).2 - (j.2 : ℝ)| ≤ K) (ht' : t ∈ S) :
    A 0 (W 0 t) = A 0 (W 0 o) := by
  refine same_label_of_bounded_lifts (p₁ := fun i => W i t) (p₂ := fun i => W i o)
    hr ht hw hs (fun i => horb i t ht') (fun i => horb i o ho) (K := K) ?_
  intro i
  constructor
  · refine arc_no_jump (f := fun x => (W i x).1) hc ho (hW i).fst hK ?_ ht'
    intro x hx
    obtain ⟨j, hj, _⟩ := htor i x hx
    exact ⟨j.1, hj⟩
  · refine arc_no_jump (f := fun x => (W i x).2) hc ho (hW i).snd hK ?_ ht'
    intro x hx
    obtain ⟨j, _, hj⟩ := htor i x hx
    exact ⟨j.2, hj⟩

/-- Two normalized orbits with the same first `n` symbols have
initial labels separated by strictly less than `1 / Q r n`. -/
theorem common_prefix (hr : ∀ i, 0 < r i)
    (hx : ∀ i, x (i+1) = x i / r i - weight (r (i+1)) (w i))
    (hy : ∀ i, y (i+1) = y i / r i - weight (r (i+1)) (z i))
    (hc : ∀ i < n, w i = z i) (hxn : x n ∈ Ico u (u+1)) (hyn : y n ∈ Ico u (u+1)) :
    |x 0 - y 0| < 1 / Q r n := by
  have he : x n - y n = Q r n * (x 0 - y 0) := by
    apply label_difference
    intro i hi
    rw [hx, hy, hc i hi, sub_div]
    abel
  have hb : |x n - y n| < 1 := by
    rw [abs_lt]
    constructor <;> linarith only [hxn.1, hxn.2, hyn.1, hyn.2]
  rw [he, abs_mul, abs_of_pos (Q_pos hr n), mul_comm] at hb
  exact (lt_div_iff₀ (Q_pos hr n)).mpr hb

/-- Infinite future lattice symbols determine the initial label. -/
theorem future_determines_label (hr : ∀ i, r i ∈ Ioc (0 : ℝ) 1)
    (ht : ∀ i, 1 + r (i+1) ≤ (r i)⁻¹)
    (hx : ∀ i, x (i+1) = x i / r i - weight (r (i+1)) (w i))
    (hy : ∀ i, y (i+1) = y i / r i - weight (r (i+1)) (w i))
    (hxn : ∀ i, x i ∈ Ico u (u+1)) (hyn : ∀ i, y i ∈ Ico u (u+1)) :
    x 0 = y 0 := by
  by_contra hne
  have hd := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := Q_unbounded hr ht (1 / |x 0 - y 0|)
  have hp := fun i => (hr i).1
  have hb := common_prefix hp hx hy (fun _ _ => rfl) (hxn n) (hyn n)
  rw [lt_div_iff₀ (Q_pos hp n), mul_comm] at hb
  exact ((div_lt_iff₀ hd).mp hn).asymm hb

end CriticalAMO.LabelLattice
