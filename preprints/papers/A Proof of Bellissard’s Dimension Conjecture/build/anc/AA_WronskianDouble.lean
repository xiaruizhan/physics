module

public import AA_WronskianCycle
public import AA_CenterFlux
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Ring

/-! # Two turns of a real trace-zero cycle

Use Fin q × Bool so both choices of central phase have exactly the
same permutation. Only the vector sign changes on the final edge.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Wronskian
open Matrix ConePositive RotationJet ConeBridge PositiveCycle
open Tangent (Jet Mat c0 p0 q0)
open Complex (I)

variable {ι : Type*} [Fintype ι] {S : Equiv.Perm ι} {h e k : ℝ} {s : ℂ}

/-- The (F5) horizontal response telescopes over any signed cycle
and is exactly r(k) after mass normalization. -/
theorem Cycle.horizontal (c : Cycle S h e s k) (hs : ‖s‖ = 1)
    (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) :
    c.L (Response.H e s k) = ConePositive.r k := by
  have hv (i : ι) : ‖wave s (I*k) (c.a i) (c.x i) (c.y i)‖ = ‖c.y (S i)‖ := by
    obtain ⟨ε,hε,_,hy⟩ := c.step i
    have he : ε * c.y (S i) = -wave s (I*k) (c.a i) (c.x i) (c.y i) := by
      rw [← hy]
      simp [F,ConePairing.laurent,z,c0,p0,q0,wave]
      ring
    have hn : ‖ε‖ = 1 := by
      have hh : ‖ε‖^2 = 1 := by rw [← norm_pow,hε,norm_one]
      nlinarith [norm_nonneg ε]
    rw [← norm_neg,← he,norm_mul,hn,one_mul]
  have hm : (∑ i, ((‖c.x i‖:ℂ)^2 + (‖c.y i‖:ℂ)^2)) = 1 := by exact_mod_cast c.mass
  rw [Finset.sum_add_distrib] at hm
  simp only [L,A,Response.rank_H hs hS (c.plane _),hv,← Finset.mul_sum,Finset.sum_add_distrib]
  rw [Equiv.sum_comp S (fun i => (‖c.y i‖:ℂ)^2),add_comm,hm,mul_one]

/-- On the last index of each loop, switch to the other initial vector. -/
def twice (q : ℕ) : Equiv.Perm (Fin q × Bool) :=
  Equiv.ofBijective (fun i => (finRotate q i.1, if i.1.val+1=q then !i.2 else i.2))
    (Finite.injective_iff_bijective.mp (by
      rintro ⟨i,b⟩ ⟨j,c⟩ he
      have hi : i = j := (finRotate q).injective (congrArg Prod.fst he)
      subst j
      have hb := congrArg Prod.snd he
      by_cases h : i.val+1=q <;> simp [h] at hb <;> simp [hb]))

variable {q : ℕ}

theorem twice_inner (i : Fin q) (hi : i.val+1 < q) (b : Bool) :
    twice q (i,b) = (⟨i.val+1,hi⟩,b) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt i.pos)
  obtain ⟨j,hj⟩ := i
  change j+1 < n+1 at hi
  change (finRotate (n+1) ⟨j,hj⟩, if j+1=n+1 then !b else b) = _
  rw [finRotate_of_lt (Nat.lt_of_succ_lt_succ hi),ite_eq_right hi.ne]

theorem twice_last (i : Fin q) (hi : i.val+1 = q) (b : Bool) :
    twice q (i,b) = (⟨0,i.pos⟩,!b) := by
  obtain ⟨j,hj⟩ := i
  change j+1=q at hi
  subst q
  change (finRotate (j+1) ⟨j,hj⟩, if j+1=j+1 then !b else b) = _
  rw [finRotate_last',ite_eq_left rfl]

/-- A signed finite orbit before choosing a scalar normalization. -/
structure Raw (S : Equiv.Perm ι) (h e : ℝ) (s : ℂ) (k : ℝ) where
  a : ι → Circle
  x : ι → ℂ
  y : ι → ℂ
  phase : ∀ i, a (S i) = rot h (a i)
  plane : ∀ i, RealPlane k (x i) (y i)
  step : ∀ i, ∃ ε : ℂ, ε^2 = 1 ∧
    F e s k (a i) 0 0 * x i + F e s k (a i) 0 1 * y i = ε * x (S i) ∧
    F e s k (a i) 1 0 * x i + F e s k (a i) 1 1 * y i = ε * y (S i)
  nonzero : ∃ i, x i ≠ 0

namespace Raw
variable (b : Raw S h e s k)

def mass := ∑ i, (‖b.x i‖^2 + ‖b.y i‖^2)
def scalar := (Real.sqrt b.mass)⁻¹

theorem mass_pos : 0 < b.mass := by
  obtain ⟨i,hi⟩ := b.nonzero
  exact Finset.sum_pos' (fun _ _ => by positivity)
    ⟨i,Finset.mem_univ _,add_pos_of_pos_of_nonneg
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi)) (sq_nonneg _)⟩

def normalized : Cycle S h e s k where
  a := b.a
  x i := b.scalar * b.x i
  y i := b.scalar * b.y i
  phase := b.phase
  plane := by
    intro i
    obtain ⟨hx,hy⟩ := b.plane i
    unfold RealPlane
    simp only [map_mul,Complex.conj_ofReal]
    constructor
    · linear_combination (b.scalar:ℂ)*hx
    · linear_combination (b.scalar:ℂ)*hy
  step := by
    intro i
    obtain ⟨ε,hε,hx,hy⟩ := b.step i
    refine ⟨ε,hε,?_,?_⟩
    · linear_combination (b.scalar:ℂ)*hx
    · linear_combination (b.scalar:ℂ)*hy
  mass := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,
      ← mul_add,← Finset.mul_sum]
    change b.scalar^2 * b.mass = 1
    rw [scalar,inv_pow,Real.sq_sqrt b.mass_pos.le,inv_mul_cancel₀ b.mass_pos.ne']

theorem response {D : Jet}
    (hz : ∑ i, (rankJ (b.x i) (b.y i) * (N e s k (b.a i) * eval z D (b.a i))).trace = 0)
    (hs : ‖s‖ = 1) (hS : e*s*(I*k)+(1-(I*k)^2)*(s^2-1) = 0) :
    b.normalized.Responds D := by
  have he (i) : b.normalized.A i = (b.scalar:ℂ)^2 • rankJ (b.x i) (b.y i) := by
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Cycle.A,normalized,rankJ] <;> ring
  refine ⟨?_, b.normalized.horizontal hs hS⟩
  simp only [Cycle.L,he,smul_mul_assoc,trace_smul,smul_eq_mul,← Finset.mul_sum]
  exact (congrArg (fun v => (b.scalar:ℂ)^2 * v) hz).trans (mul_zero _)

end Raw

/-- Coordinate pair action in the same Laurent basis as rankJ. -/
abbrev Pair := ℂ × ℂ

def mv (D : Mat) (v : Pair) : Pair :=
  (D 0 0 * v.1 + D 0 1 * v.2,D 1 0 * v.1 + D 1 1 * v.2)

theorem mv_mul (M D : Mat) (v : Pair) : mv (M*D) v = mv M (mv D v) := by
  ext <;> simp [mv,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem mv_one (v : Pair) : mv 1 v = v := by simp [mv]
theorem mv_neg_one (v : Pair) : mv (-1) v = -v := by ext <;> simp [mv]

def start (D : Mat) (v : Pair) (b : Bool) := if b then mv D v else v

def orbitPair (q : ℕ) (D : ℕ → Mat) (v : Pair) (i : Fin q × Bool) :=
  mv (D i.1.val) (start (D q) v i.2)

variable {D E V M N' W : ℕ → Mat}

/-- On the last edge of the first turn the vector is Dv; on the last
edge of the second turn the vector is −v. -/
theorem orbitPair_step (c : Periodic.Cycle q M N' W D E V)
    (hD : D q * D q = -1) (v : Pair) (i : Fin q × Bool) :
    mv (M i.1.val) (orbitPair q D v i) = orbitPair q D v (twice q i) ∨
    mv (M i.1.val) (orbitPair q D v i) = -orbitPair q D v (twice q i) := by
  obtain ⟨i,b⟩ := i
  have he : mv (M i.val) (orbitPair q D v (i,b)) =
      mv (D (i.val+1)) (start (D q) v b) := by
    rw [c.prod _ i.isLt, mv_mul]
    rfl
  dsimp only
  rw [he]
  rcases lt_or_eq_of_le (show i.val+1 ≤ q from i.isLt) with h|h
  · rw [twice_inner i h]
    exact Or.inl rfl
  · rw [twice_last i h,h]
    cases b
    · exact Or.inl (by simp [orbitPair,c.start,mv_one,start])
    · exact Or.inr (by simp [orbitPair,c.start,mv_one,start,← mv_mul,hD,mv_neg_one])

theorem orbitPair_sum (c : Periodic.Cycle q M N' W D E V)
    (hd : ∀ i ≤ q, (D i).det = 1) (ht : (D q).trace = 0) (v : Pair) :
    ∑ i : Fin q × Bool, (rankJ (orbitPair q D v i).1 (orbitPair q D v i).2 *
      (N' i.1.val * W i.1.val)).trace = 0 := by
  let A := rankJ v.1 v.2 + rankJ (mv (D q) v).1 (mv (D q) v).2
  have ha : A = (v.1 * (mv (D q) v).2 - v.2 * (mv (D q) v).1) • D q :=
    cycle_rank (hd q le_rfl) ht _ _
  have hs := c.sum_zero ha
  rw [← Fin.sum_univ_eq_sum_range] at hs
  rw [Fintype.sum_prod_type]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hs
  rw [Fintype.sum_bool,add_comm,← trace_add,← add_mul]
  have hi := i.isLt.le
  simp only [Periodic.transport,A,mul_add,add_mul,rank_transport (hd _ hi) (c.left _ hi)]
  rfl


end CriticalAMO.Wronskian
