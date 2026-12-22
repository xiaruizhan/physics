module

public import AA_GaussDyadic
public import AA_WronskianVisits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Simultaneous grid approximations for every finite convergent -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Gauss
open Filter Wronskian
open scoped Topology

def numer (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => a (n+1) * numer a (n+1) + numer a n

def denom (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a 0
  | n+2 => a (n+1) * denom a (n+1) + denom a n

def convergent (a : ℕ → ℕ) (n : ℕ) : ℝ := numer a n / (denom a n:ℝ)

theorem denom_data {a : ℕ → ℕ} (ha : ∀ i, 0 < a i) : DenomData a (denom a) :=
  ⟨ha,rfl,rfl,fun _ => rfl⟩

variable {a : ℕ → ℕ}

theorem convergent_det (a : ℕ → ℕ) (j : ℕ) :
    (numer a (j+1):ℤ)*denom a j - (numer a j:ℤ)*denom a (j+1) = (-1)^j := by
  induction j with
  | zero => simp [numer,denom]
  | succ j ih =>
    rw [show numer a (j+2) = _ from numer.eq_3 a j,show denom a (j+2) = _ from denom.eq_3 a j,
      pow_succ,← ih]
    push_cast
    ring

theorem convergent_coprime (a : ℕ → ℕ) (j : ℕ) : (numer a j).Coprime (denom a j) := by
  refine Nat.coprime_of_dvd fun k hk hp hq => ?_
  have h₁ := Int.natCast_dvd_natCast.mpr hp
  have h₂ := Int.natCast_dvd_natCast.mpr hq
  have hd : (k:ℤ) ∣ (-1:ℤ)^j := by
    rw [← convergent_det a j]
    exact dvd_sub (dvd_mul_of_dvd_right h₂ _) (dvd_mul_of_dvd_left h₁ _)
  have ho := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_pow,Int.natAbs_neg,Int.natAbs_one,one_pow,Int.natAbs_natCast] at ho
  exact hk.ne_one (Nat.dvd_one.mp ho)

private def det (a : ℕ → ℕ) (j n : ℕ) : ℝ :=
  (numer a n:ℝ)*denom a j - (numer a j:ℝ)*denom a n

private theorem det_step (a : ℕ → ℕ) (j n : ℕ) :
    det a j (n+2) = a (n+1)*det a j (n+1) + det a j n := by
  unfold det
  rw [numer.eq_3 a n,denom.eq_3 a n]
  push_cast
  ring

private theorem det_one (a : ℕ → ℕ) (j : ℕ) : |det a j (j+1)| = 1 := by
  have he : det a j (j+1) = (-1:ℝ)^j := by
    unfold det
    exact_mod_cast convergent_det a j
  rw [he,abs_pow,abs_neg,abs_one,one_pow]

private theorem det_bound (ha : ∀ i, 0 < a i) (j m : ℕ) :
    |det a j (j+m)| * denom a j ≤ denom a (j+m) := by
  have d := denom_data ha
  induction m using Nat.twoStepInduction with
  | zero => simp [det]
  | one => rw [det_one,one_mul]; exact Nat.cast_le.mpr (d.mono (Nat.le_succ _))
  | more m ih ih' =>
    rw [← Nat.add_assoc, det_step, d.succ]
    push_cast
    refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)).trans ?_
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left ih' (Nat.cast_nonneg _)) ih

theorem convergent_approx (ha : ∀ i, 0 < a i) {j n : ℕ} (h : j ≤ n) :
    Approx (convergent a n) (denom a j) := by
  have d := denom_data ha
  refine ⟨d.positive _, numer a j, convergent_coprime _ _, ?_⟩
  have hn : 0 < (denom a n:ℝ) := Nat.cast_pos.mpr (d.positive _)
  have hj : 0 < (denom a j:ℝ) := Nat.cast_pos.mpr (d.positive _)
  rw [convergent,div_mul_eq_mul_div,div_sub' hn.ne',mul_comm (denom a n:ℝ) (numer a j:ℝ),
    abs_div,abs_of_pos hn,
    div_le_div_iff₀ hn hj,one_mul]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  exact det_bound ha j m

theorem tendsto_denom (ha : ∀ i, 0 < a i) : Tendsto (denom a) atTop atTop := by
  have d := denom_data ha
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide)).eventually
    (eventually_ge_atTop b)).exists
  exact (eventually_ge_atTop (2*n)).mono fun _ hi =>
    (hn.trans (d.double n)).trans (d.mono hi)

variable {α : ℝ}

def residual (α : ℝ) (n : ℕ) :=
  α * (denom (digitPath α) n : ℝ) - numer (digitPath α) n

theorem Typical.residual_step (hα : Typical α) (n : ℕ) :
    residual α (n+1) = -ratios α (n+1) * residual α n := by
  have hr (i : ℕ) : ((digitPath α i:ℝ) + ratios α (i+1)) * ratios α i = 1 := by
    rw [← ratio_eq,inv_mul_cancel₀ (hα.1 i).1.1.ne']
  induction n with
  | zero =>
    change α * ((digitPath α 0):ℝ) - (1:ℕ) = -ratios α 1 * (α * (1:ℕ) - (0:ℕ))
    push_cast
    have h := hr 0
    change (_ + _) * α = 1 at h
    linarith only [h]
  | succ i ih =>
    have he : residual α (i+2) = (digitPath α (i+1):ℝ) * residual α (i+1) +
        residual α i := by
      unfold residual
      rw [denom.eq_3 _ i,numer.eq_3 _ i]
      push_cast
      ring
    rw [he,ih]
    linarith only [congrArg (fun x => x * residual α i) (hr (i+1))]

theorem Typical.residual_bound (hα : Typical α) (n : ℕ) : |residual α n| ≤ 1 := by
  induction n with
  | zero =>
    have h : α ∈ Set.Ioo (0:ℝ) 1 := (hα.1 0).1
    simpa [residual,denom,numer,abs_of_pos h.1] using h.2.le
  | succ n ih =>
    rw [hα.residual_step,abs_mul,abs_neg,abs_of_pos (hα.1 _).1.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hα.1 _).1.2.le).trans ih

theorem Typical.tendsto_convergent (hα : Typical α) :
    Tendsto (convergent (digitPath α)) atTop (𝓝 α) := by
  have ha : ∀ i, 0 < digitPath α i := fun i => (hα.1 i).2.2.1
  have hd := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_denom ha)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hd)
  intro i
  have hp : 0 < (denom (digitPath α) i:ℝ) := Nat.cast_pos.mpr ((denom_data ha).positive i)
  rw [Real.norm_eq_abs,convergent,div_sub' hp.ne',abs_div,abs_of_pos hp,
    abs_sub_comm,mul_comm (denom (digitPath α) i:ℝ) α]
  exact div_le_div_of_nonneg_right (hα.residual_bound i) hp.le


end CriticalAMO.Gauss
