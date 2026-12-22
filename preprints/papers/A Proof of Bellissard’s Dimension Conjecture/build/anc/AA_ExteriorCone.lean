module

public import AA_OuterBarrier
public import AA_NormalTrace

/-! # Uniform exterior growth (HorizontalAudit §2)

Cayley–Hamilton gives a perturbed second-order recurrence. Its cone
compares successive norms, without freezing eigenspaces. The loss
from the cosine is a bounded coboundary at every nonresonant h.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.Exterior
open Matrix RealUpper GaussianEnd Cohomology Tangent
open FrameSection (Vec)
open Complex (I)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h η : ℝ} {p q : Point}

def a (x : ℝ) : ℝ := (phase x).re

theorem a_bound (x : ℝ) : |a x| ≤ 1 := by
  simpa [a,norm_phase] using Complex.abs_re_le_norm (phase x)

theorem inv_phase (x : ℝ) : (phase x)⁻¹ = conj (phase x) := by
  simpa using (phase_conj x).symm

theorem trace_real (p : Point) (x : ℝ) :
    (p.matrix x).trace.re = p.e - 2*a x := by
  simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0,
    trace_fin_two,inv_phase,a]
  ring

theorem phase_diff (h x : ℝ) :
    ‖phase x - phase (x+h : ℝ)‖ = ‖rotation h - 1‖ := by
  rw [Complex.ofReal_add,phase_add,norm_sub_rev,← sub_one_mul,norm_mul]
  simp [norm_phase]

theorem matrix_diff (hk : |p.k| ≤ 1) (h x : ℝ) :
    ‖p.matrix (x+h : ℝ) - p.matrix x‖ ≤ 2*‖rotation h - 1‖ := by
  obtain ⟨-,hp,hq⟩ := coeff_bound p.e p.phase_unit hk
  let T := phase x
  let U := phase (x+h : ℝ)
  have he : p.matrix (x+h : ℝ) - p.matrix x =
      (T-U) • p0 (I*p.k) + (T⁻¹-U⁻¹) • q0 (I*p.k) := by
    simp only [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,id_eq,T,U,sub_smul]
    abel
  have hi : ‖T⁻¹-U⁻¹‖ = ‖rotation h - 1‖ := by
    dsimp only [T,U]
    rw [inv_phase,inv_phase,← map_sub,Complex.norm_conj,phase_diff]
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,hi,show ‖T-U‖ = _ from phase_diff h x,two_mul]
  exact add_le_add (mul_le_of_le_one_right (norm_nonneg _) hp)
    (mul_le_of_le_one_right (norm_nonneg _) hq)

theorem exp_lower (x : ℝ) :
    Real.exp ((1-a x)/4) ≤ 3-2*a x := by
  obtain ⟨ha,hb⟩ := abs_le.mp (a_bound x)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-((1-a x)/4)))
    (show 0 ≤ 3-2*a x by linarith)
  rw [Real.exp_neg,← div_eq_mul_inv] at he
  have hl : 1 ≤ (3-2*a x) / Real.exp ((1-a x)/4) :=
    le_trans (by nlinarith) he
  simpa using (le_div_iff₀ (Real.exp_pos _)).mp hl

theorem cone (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hh : 4*‖rotation h - 1‖ ≤ η) (x : ℝ) (v : Vec)
    (hv : ‖v‖ ≤ ‖p.matrix x *ᵥ v‖) :
    Real.exp ((1-a x)/4)*‖p.matrix x *ᵥ v‖ ≤
      ‖p.matrix (x+h : ℝ) *ᵥ (p.matrix x *ᵥ v)‖ := by
  let A := p.matrix x
  let B := p.matrix (x+h : ℝ)
  let w := A *ᵥ v
  have heq : A.trace • w - v = B *ᵥ w - (B-A) *ᵥ w := by
    rw [sub_mulVec,sub_sub_cancel]
    unfold w
    rw [mulVec_mulVec,Normal.CH,show A.det = 1 from p.sl x,one_smul,sub_mulVec,
      smul_mulVec,one_mulVec]
  have htr : 4 + η - 2*a x ≤ ‖A.trace‖ :=
    le_trans (by unfold A; rw [trace_real]; linarith) (Complex.re_le_norm _)
  have hl : 2 * ‖B-A‖ ≤ η := by
    have hm : ‖B-A‖ ≤ 2*‖rotation h - 1‖ := matrix_diff hk h x
    linarith
  have hc := norm_sub_norm_le (A.trace • w) v
  rw [norm_smul,heq] at hc
  have ht := (norm_sub_le (B *ᵥ w) ((B-A) *ᵥ w)).trans
    (add_le_add_right (action_bound _ _) _)
  change ‖v‖ ≤ ‖w‖ at hv
  change _ * ‖w‖ ≤ ‖B *ᵥ w‖
  linarith [mul_le_mul_of_nonneg_right (exp_lower x) (norm_nonneg w),
    mul_le_mul_of_nonneg_right htr (norm_nonneg w),
    mul_le_mul_of_nonneg_right hl (norm_nonneg w)]

theorem first_entry (hk : |p.k| ≤ 1) (he : 4 ≤ p.e) :
    1 ≤ ‖p.matrix 0 0 0‖ := by
  have hm : p.matrix 0 0 0 = p.e - p.s*(I*p.k) - 1 - 1 := by
    simp [Point.matrix,raw,LaurentEnd.transfer,ConePairing.laurent,c0,p0,q0,phase]
  have hk' : ‖p.s*(I*p.k)‖ ≤ 1 := by simpa [norm_mul,p.phase_unit]
  have ht := norm_sub_norm_le (p.e : ℂ) (p.s*(I*p.k))
  rw [Complex.norm_real,Real.norm_eq_abs] at ht
  rw [hm]
  have hu := norm_sub_norm_le (p.e-p.s*(I*p.k)) 1
  have hv := norm_sub_norm_le (p.e-p.s*(I*p.k)-1) 1
  rw [norm_one] at hu hv
  linarith [le_abs_self p.e]

theorem seed (hk : |p.k| ≤ 1) (he : 4 ≤ p.e) {A : ℝ} (hA : 0 ≤ A) :
    ∃ v : Vec, A = ‖v‖ ∧ ‖v‖ ≤ ‖p.matrix 0 *ᵥ v‖ := by
  let v : Vec := ![(A:ℂ),0]
  have hl : A ≤ ‖v‖ := by simpa [v,abs_of_nonneg hA] using norm_le_pi_norm v 0
  have hu : ‖v‖ ≤ A := by
    apply (pi_norm_le_iff_of_nonneg hA).mpr
    intro i
    fin_cases i <;> simp [v,abs_of_nonneg hA,hA]
  refine ⟨v,le_antisymm hl hu,hu.trans (le_trans ?_ (norm_le_pi_norm _ 0))⟩
  simp [v,Matrix.mulVec,dotProduct,Fin.sum_univ_two,abs_of_nonneg hA]
  exact le_mul_of_one_le_left hA (first_entry hk he)

def primitive (h x : ℝ) : ℝ := (phase x / (rotation h - 1)).re

theorem primitive_bound (h x : ℝ) :
    |primitive h x| ≤ ‖rotation h - 1‖⁻¹ := by
  exact (Complex.abs_re_le_norm _).trans (by simp [norm_phase,one_div])

theorem primitive_shift (hd : Gauss.SmallDivisor h) (x : ℝ) :
    primitive h (x+h) - primitive h x = a x := by
  have hn : rotation h - 1 ≠ 0 := by simpa using nonresonant hd (n:=1) one_pos
  unfold primitive a
  rw [← Complex.sub_re,Complex.ofReal_add,phase_add,← sub_div,← sub_one_mul,
    mul_div_cancel_left₀ _ hn]

theorem orbit_step {u : ℤ → Vec} (hu : Orbit h 0 p.matrix u)
    (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e) (hh : 4*‖rotation h - 1‖ ≤ η)
    (n : ℕ) (hv : ‖u n‖ ≤ ‖u ((n:ℤ)+1)‖) :
    Real.exp ((1-a (n*h))/4)*‖u ((n:ℤ)+1)‖ ≤ ‖u ((n:ℤ)+1+1)‖ := by
  rw [hu,zero_add,Int.cast_natCast] at hv
  rw [hu ((n:ℤ)+1),hu,zero_add,zero_add,Int.cast_add,Int.cast_natCast,
    Int.cast_one,add_mul,one_mul]
  exact cone hk he hh _ _ hv

/-- For every fixed admissible frequency the initial vector can absorb
the size of the primitive; the exponential rate is absolute. -/
theorem expands (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hh : 4*‖rotation h - 1‖ ≤ η) (hd : Gauss.SmallDivisor h) :
    Expands h p.matrix (Real.exp (1/4)) := by
  let K := ‖rotation h - 1‖⁻¹
  have hK : 0 ≤ K := by unfold K; positivity
  have he' : 4 ≤ p.e := by linarith [norm_nonneg (rotation h-1)]
  obtain ⟨v,hv,hv'⟩ := seed hk he' (Real.exp_pos ((1+2*K)/4)).le
  refine ⟨v,fun u hu h₀ n => ?_⟩
  have hc (m : ℕ) : ‖u m‖ ≤ ‖u ((m:ℤ)+1)‖ ∧
      Real.exp ((m+1+K-primitive h (m*h))/4) ≤ ‖u ((m:ℤ)+1)‖ := by
    induction m with
    | zero =>
      have hu₁ : u 1 = p.matrix 0 *ᵥ v := by simpa [h₀] using hu 0
      simp only [Nat.cast_zero,zero_mul,zero_add,hu₁,h₀]
      refine ⟨hv',le_trans ?_ hv'⟩
      rw [← hv,Real.exp_le_exp]
      have hb : -K ≤ primitive h 0 := (abs_le.mp (primitive_bound h 0)).1
      linarith
    | succ m ih =>
      have hs := orbit_step hu hk he hh m ih.1
      rw [Nat.cast_succ]
      refine ⟨le_trans (le_mul_of_one_le_left (norm_nonneg _) ?_) hs,le_trans ?_ hs⟩
      · rw [Real.one_le_exp_iff]
        linarith [(abs_le.mp (a_bound (m*h))).2]
      · refine le_trans ?_ (mul_le_mul_of_nonneg_left ih.2 (Real.exp_pos _).le)
        rw [← Real.exp_add,Real.exp_le_exp,Nat.cast_succ,add_mul,one_mul]
        linarith [primitive_shift hd (m*h)]
  cases n with
  | zero =>
    rw [pow_zero,Nat.cast_zero,h₀,← hv,Real.one_le_exp_iff]
    linarith
  | succ n =>
    rw [Nat.cast_succ,← Real.exp_natCast_mul,Nat.cast_succ]
    refine le_trans ?_ (hc n).2
    rw [Real.exp_le_exp]
    have hb : primitive h (n*h) ≤ K := (abs_le.mp (primitive_bound h _)).2
    linarith

theorem rate (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hs : 4*‖rotation h - 1‖ ≤ η) (hd : Gauss.SmallDivisor h)
    (hh : 0 < h) (hq : |q.k| ≤ 1) (H : Step h p.matrix q.matrix) :
    1/4 ≤ h * Real.log (2 * (|q.e| + 3)) := by
  obtain ⟨G⟩ := H.grid hh q.sl q.period
  rw [← Real.log_exp (1/4)]
  refine G.rate q.sl (expands hk he hs hd) (Real.exp_pos _)
    (by linarith [abs_nonneg q.e]) (fun x v => (action_bound _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((inv_norm_le (q.sl x)).trans (transfer_bound q.e q.phase_unit hq x))
      (by norm_num)) (norm_nonneg _)

theorem small (hk : |p.k| ≤ 1) (he : 4 + η ≤ p.e)
    (hs : 4*‖rotation h - 1‖ ≤ η) (hd : Gauss.SmallDivisor h)
    (hh : 0 < h) (hh' : h ≤ 1/32) (hq : |q.k| ≤ 1) (H : Step h p.matrix q.matrix) :
    q.k^2 ≤ Real.exp (-(1/(4*h))) := by
  by_cases h0 : q.k = 0
  · rw [h0]; simpa using (Real.exp_pos (-(1/(4*h)))).le
  have hn : 0 < |q.k| := abs_pos.mpr h0
  have hr := rate hk he hs hd hh hq H
  have hb : 2*(|q.e|+3)*|q.k| ≤ (2:ℝ)^4 := by
    linarith [energy_times_height q.phase_unit q.surface hq]
  have hu := Real.log_le_log (by positivity) hb
  rw [Real.log_mul (by positivity) hn.ne',Real.log_pow] at hu
  norm_num at hu
  have h3 : 8 ≤ 1/4 / h := (le_div_iff₀ hh).mpr (by linarith)
  rw [← sq_abs,← Real.log_le_log_iff (by positivity : 0 < |q.k|^2) (Real.exp_pos _),
    Real.log_exp,Real.log_pow,← div_div]
  norm_num
  linarith [(div_le_iff₀' hh).mpr hr,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem threshold (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      4*‖rotation h - 1‖ ≤ η ∧ h ≤ 1/32 := by
  have hc : Continuous (fun x : ℝ => 4*‖rotation x - 1‖) := by
    simp only [Cohomology.rotation,Circle.coe_exp]
    fun_prop
  have h₀ : 4*‖rotation 0 - 1‖ < η := by
    simpa [Cohomology.rotation] using hη
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp
    (hc.continuousAt.eventually (gt_mem_nhds h₀))
  refine ⟨min ε (1/32),by positivity,fun h hh ht => ⟨?_,(lt_min_iff.mp ht).2.le⟩⟩
  have hd : dist h 0 < ε := by
    simpa [Real.dist_eq,abs_of_pos hh] using (lt_min_iff.mp ht).1
  exact (hb hd).le

/-- The small-output implication in (A6), including exclusion of
the boundary. Neither the exponential constant nor the cutoff
depends on any parameter other than the indicated gap η. -/
theorem barrier (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ → Gauss.SmallDivisor h →
      ∀ p q : Point, |p.k| ≤ 1 → 4 + η ≤ p.e → Step h p.matrix q.matrix →
      |q.k| ≤ 1 → q.k^2 ≤ Real.exp (-(1/(4*h))) ∧ |q.k| < 1 := by
  obtain ⟨δ,hδ,ht⟩ := threshold hη
  refine ⟨δ,hδ,fun h hh hs hd p q hk he H hq => ?_⟩
  obtain ⟨ha,hb⟩ := ht h hh hs
  have ht' := small hk he ha hd hh hb hq H
  refine ⟨ht',?_⟩
  have hlt := ht'.trans_lt (Real.exp_lt_one_iff.mpr (by exact neg_lt_zero.mpr (by positivity)))
  nlinarith [sq_abs q.k]

end CriticalAMO.Monodromy.Exterior
