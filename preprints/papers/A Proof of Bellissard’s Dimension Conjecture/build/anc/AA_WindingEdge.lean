module

public import AA_WindingSeam
public import AA_WindingWindow
public import AA_ActualWindow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # W11 from the proved small-coupling band A7 -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice RotationJet Monodromy Monodromy.Exterior
open Filter

variable {h y d C ε : ℝ} {p : P}

private theorem phase_error (hh : 0 ≤ h) (hp : p ∈ cell) :
    |(phase h p).im - (untwisted p).im| ≤ 2*h := by
  rw [← Complex.sub_im]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [phase,← mul_sub_one,norm_mul,untwisted_unit hp,one_mul,
    Angle.phase,Circle.coe_exp,mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have ht : 0 ≤ twist h p.2 := by unfold twist; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg ht]
  have hm : max 0 (2*|p.2|-1/2) ≤ 1/2 := max_le (by norm_num) (by linarith [hp.2.1])
  refine (mul_le_mul_of_nonneg_left hm (mul_nonneg pi_pos.le hh)).trans ?_
  linarith [mul_le_mul_of_nonneg_right pi_lt_four.le hh]

theorem physical_error (hh : 0 ≤ h) (hp : p ∈ cell) :
    |physical h p - energy p| ≤ 32*h := by
  by_cases hy : |p.2| ≤ 1/4
  · rw [physical_center hy,sub_self,abs_zero]
    positivity
  have hk₀ : 1/4 < |coupling p.2| := (lt_of_not_ge hy).trans_le (coupling_lower hp.2.1)
  have hk₁ := coupling_upper hp.2.1
  have hk : coupling p.2 ≠ 0 := abs_pos.mp (by linarith)
  have hr : 2*(1+(coupling p.2)^2)*(untwisted p).im = -(energy p * coupling p.2) := by
    simp only [untwisted,Energy.phase,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_im,zero_mul,mul_one,add_zero,zero_add,Energy.r]
    exact mul_div_cancel₀ _ (by positivity)
  have he : (physical h p - energy p)*coupling p.2 =
      -(2*(1+(coupling p.2)^2))*((phase h p).im - (untwisted p).im) := by
    rw [sub_mul,physical,ite_eq_right hk,div_mul_cancel₀ _ hk]
    linarith only [hr]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hk)
  rw [← abs_mul,he,abs_mul,abs_neg,abs_of_pos (by positivity : 0 < 2*(1+(coupling p.2)^2))]
  have hk₂ : (coupling p.2)^2 ≤ 1 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hk₁ |>.trans (by norm_num)
  refine (mul_le_mul (show 2*(1+(coupling p.2)^2) ≤ 4 by linarith) (phase_error hh hp)
    (abs_nonneg _) (by norm_num)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hk₀.le hh]

/-- The canonical representative differs at k=0 only; both choices
have the same coordinates (b,e) on the quotient surface. -/
def canonical (u : Point) := if u.k = 0 then harper u.e else u

theorem canonical_data (u : Point) :
    (canonical u).e = u.e ∧ (canonical u).k = u.k ∧
    ((canonical u).k = 0 → (canonical u).s = -1) := by
  by_cases hk : u.k = 0
  · simp [canonical,hk,harper]
  · simp [canonical,hk]

theorem canonical_coord (u : Point) : coord (canonical u) = coord u := by
  by_cases hk : u.k = 0
  · simp [canonical,hk,harper,coord]
  · simp [canonical,hk]

/-- Only an identification of finite-chart height on the double cover.
It does not assume flatness, a uniform error or a crossing. -/
def HeightLift (h : ℝ) (F : P → P) : Prop :=
  ∀ p (hp : p ∈ cell) (q : Point), ChartGraph h (coord (point h p hp)) (.inl (coord q)) →
    |q.k| ≤ 1 → ∃ j : ℤ, |(F p).2-j| ≤ 1/2 ∧ |coupling ((F p).2-j)| = |q.k|

def EdgeEstimate (d : ℝ) : Prop :=
  ∀ h : ℝ, 0 < h → h < d → Gauss.SmallDivisor h →
    ∀ p : Point, |p.e-4| ≤ d → |p.k| ≤ 1 → Flat h p

theorem actual_estimate : ∃ d, d ∈ Ioc (0:ℝ) 1 ∧ EdgeEstimate d := by
  obtain ⟨d,hd,hu,he⟩ := edge_flat
  exact ⟨d,⟨hd,hu⟩,he⟩

variable {F : P → P}

theorem edge_point (hA : EdgeEstimate d) (hh : 0 < h) (hs : h < d/128)
    (hD : Gauss.SmallDivisor h) (hf : HeightLift h F) (hp : p ∈ cell)
    (he : energy p ∈ Icc (bandLow d) (bandHigh d)) :
    ∃ j : ℤ, ((F p).2-j)^2 ≤ exp (-(1/(8*h))) := by
  let v := point h p hp
  obtain ⟨h₁,h₂,h₃⟩ := canonical_data v
  have he' : |(canonical v).e-4| ≤ d := by
    rw [h₁]
    change |physical h p - 4| ≤ d
    obtain ⟨hl,hu⟩ := he
    unfold bandLow at hl
    unfold bandHigh at hu
    obtain ⟨h₄,h₅⟩ := abs_le.mp (physical_error hh.le hp)
    exact abs_le.mpr (by constructor <;> linarith)
  have hk' : |(canonical v).k| ≤ 1 := h₂.symm ▸ coupling_upper hp.2.1
  obtain ⟨q,-,hg,hq⟩ := hA h hh (by linarith) hD _ he' hk'
  have hq' : |q.k| ≤ 1 := by
    apply abs_le_of_sq_le_sq _ zero_le_one
    rw [one_pow]
    exact hq.trans (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨j,hj,heq⟩ := hf p hp q (by rw [← canonical_coord v]; exact hg h₃) hq'
  have h₆ := coupling_lower hj
  rw [heq] at h₆
  exact ⟨j,(sq_le_sq.mpr h₆).trans hq⟩

theorem edge_threshold (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ h : ℝ, 0 < h → h < H → exp (-(1/(8*h))) ≤ ε^2 := by
  have ht := tendsto_exp_neg_atTop_nhds_zero.comp
    (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 1/8) tendsto_inv_nhdsGT_zero)
  obtain ⟨H,hH,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (ht.eventually_lt_const (show 0 < ε^2 by positivity)))
  refine ⟨H,hH,fun x hx hs => ?_⟩
  rw [show 1/(8*x) = (1/8)*x⁻¹ by rw [one_div,mul_inv,one_div]]
  exact (h (by rwa [Real.dist_eq,sub_zero,abs_of_pos hx]) hx).le

theorem in_cell_of_band (hd : d ∈ Ioc (0:ℝ) 1) (hp : p ∈ band C d) :
    ∃ (q : P) (j : ℤ), q ∈ cell ∧ p = (q.1,q.2+j) ∧ energy q = energy p := by
  let j := ⌊p.2+1/2⌋
  let q : P := (p.1,p.2-j)
  have he : p = (q.1,q.2+j) := by simp [q]
  have hE : energy q = energy p := (energy_period q.1 q.2 j).symm.trans (congrArg energy he.symm)
  have hj : |q.2| ≤ 1/2 := by
    change |p.2 - (⌊p.2+1/2⌋:ℤ)| ≤ 1/2
    exact abs_le.mpr (by constructor <;>
      linarith [Int.floor_le (p.2+1/2),Int.lt_floor_add_one (p.2+1/2)])
  have hx : q.1 ≤ 1/2 := hp.1.2
  refine ⟨q,j,⟨⟨hp.1.1,by linarith⟩,hj,fun hq => ⟨?_,by linarith⟩⟩,he,hE⟩
  have hg : 0 < energy q := by
    rw [hE]
    exact lt_of_lt_of_le (show 0 < bandLow d by unfold bandLow; linarith [hd.2]) hp.2.2.1
  refine (show 0 ≤ q.1 from hp.1.1).lt_of_ne ?_
  intro hz
  simp only [energy,angle,cap,← hz,hq,mul_zero,sin_zero,abs_zero,zero_div,arctan_zero,
    sub_zero,one_mul,tan_pi_div_two] at hg
  exact lt_irrefl _ hg

theorem w11_of_edge (hd : d ∈ Ioc (0:ℝ) 1) (hA : EdgeEstimate d) (he : 0 < ε) :
    ∃ H : ℝ, 0 < H ∧ ∀ {h : ℝ} {G : P → P} {L M : P → ℝ} {h' : ℝ} {N : ℕ} {K : ℝ},
      Step G L M h h' N K → h < H → Gauss.SmallDivisor h → HeightLift h G → W11 G K d ε := by
  obtain ⟨R,hR,hg⟩ := edge_threshold he
  have hd₀ := hd.1
  refine ⟨min R (d/128),by positivity,?_⟩
  intro h G L M h' N K H hh hD hG p hp
  obtain ⟨q,j,hq,heq,hE⟩ := in_cell_of_band hd hp
  obtain ⟨i,hi⟩ := edge_point hA H.range.1 (lt_min_iff.mp hh).2 hD hG hq
    (by rw [hE]; exact hp.2.2)
  refine ⟨i,?_⟩
  rw [heq,H.vertical,Prod.snd_add,add_zero]
  exact abs_le_of_sq_le_sq (hi.trans (hg h H.range.1 (lt_min_iff.mp hh).1)) he.le

end CriticalAMO.Winding
