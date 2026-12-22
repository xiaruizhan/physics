module

public import AA_HarperAnalyticGrowth

/-! # Two matched pairs of samples for the real right multiplier (R8) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.HarperAnchors
open Matrix SmoothCylinder RealUpper
open Tangent (Mat)
open AntiDecay (point)
open ChartTransition (Standard inBasis)
open CriticalAMO.Frame (transfer)
open scoped Matrix.Norms.Elementwise Real

variable {h E E' : ℝ} {s t : ℂ} {X : Mat} {c : Construction h E (-1) 0}
  {W : ℂ → Mat}

/-- Nearest integer to 1/h, with ties rounded up. -/
theorem nearest (hh : 0 < h) : ∃ n : ℕ, |1 - n*h| ≤ h/2 := by
  let n := ⌊1/h + 1/2⌋₊
  have ha : (n : ℝ) ≤ 1/h + 1/2 := Nat.floor_le (by positivity)
  have hb : 1/h + 1/2 < (n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h₁ := mul_le_mul_of_nonneg_right ha hh.le
  have h₂ := mul_lt_mul_of_pos_right hb hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at h₁ h₂
  exact ⟨n,abs_le.mpr (by constructor <;> linarith)⟩

def InStrip (h : ℝ) (y : ℂ) := |y.re| ≤ h ∧ -3*h/4 ≤ y.im ∧ y.im ≤ -h/4

theorem pair (hh : 0 < h) {x : ℝ} (hx : |x| ≤ h) :
    ∃ (n : ℕ) (y w : ℂ), InStrip h y ∧ InStrip h w ∧ y.re = x ∧
      point h w + n*h = point h y + 1 := by
  obtain ⟨n,hn⟩ := nearest hh
  obtain ⟨ha,hb⟩ := abs_le.mp hn
  let l := (1 - n*h - h)/2
  let r := (-1 + n*h - h)/2
  refine ⟨n,⟨x,l⟩,⟨x,r⟩,⟨hx,?_,?_⟩,⟨hx,?_,?_⟩,rfl,?_⟩
  · change -3*h/4 ≤ l
    unfold l
    linarith
  · change l ≤ -h/4
    unfold l
    linarith
  · change -3*h/4 ≤ r
    unfold r
    linarith
  · change r ≤ -h/4
    unfold r
    linarith
  apply Complex.ext <;> simp [l,r]
  ring

theorem phases {y u : ℂ} (hh : 0 < h) (hy : y.re = 0) (hu : u.re = h) :
    project h (point h y) ≠ project h (point h u) := by
  intro he
  have hn := congrArg norm he
  rw [Reflected.norm_project,Reflected.norm_project,AntiDecay.point_im,AntiDecay.point_im,
    hy,hu,Reflected.radius,Reflected.radius,zero_div,div_self hh.ne'] at hn
  exact ((Real.exp_lt_exp.mpr (by linarith [Real.pi_pos] :
    -(2*π*1) < -(2*π*0))).ne hn.symm)

def anchor (c : Construction h E (-1) 0) (W : ℂ → Mat) (y : ℂ) :=
  c.D.F.lift W (point h y) * (c.D.F.lift W (point h 0))⁻¹

theorem anchor_det (hw : c.IsOrdinary W) (y : ℂ) : (anchor c W y).det = 1 := by
  simp [anchor,det_mul,hw.lifted_det]

theorem anchor_mul (hw : c.IsOrdinary W) (X : Mat) (y : ℂ) :
    anchor c W y * inBasis c.D.F W X (point h 0) = inBasis c.D.F W X (point h y) := by
  rw [anchor,inBasis,inBasis,← mul_assoc,mul_assoc (c.D.F.lift W (point h y)),
    nonsing_inv_mul _ (by simp [hw.lifted_det]),mul_one]

theorem right_sample (hw : c.IsOrdinary W) (p : Standard c.D.F W E' s t X)
    {y w : ℂ} {n : ℕ} (he : point h w + n*h = point h y + 1) :
    ((anchor c W y).adjugate * block h (point h w) n E * anchor c W w) *
      inBasis c.D.F W X (point h 0) =
      inBasis c.D.F W X (point h 0) * (transfer E' s t (project h (point h y)))ᵀ := by
  have hb : block h (point h w) n E * inBasis c.D.F W X (point h w) =
      inBasis c.D.F W X (point h y + 1) := by
    rw [inBasis,← mul_assoc,block_real,he,inBasis]
  rw [mul_assoc,anchor_mul hw,mul_assoc,hb,p.output,← anchor_mul hw X y,← mul_assoc,
    ← mul_assoc,adjugate_mul,anchor_det hw,one_smul,one_mul]

section Family

variable {C : ∀ E : ℝ, -1 < E → Construction h E (-1) 0}
    {V : ∀ E : ℝ, -1 < E → ℂ → Mat}
    (a : HarperAnchors h C V)
    (hv : ∀ (E : ℝ) (he : -1 < E), (C E he).IsOrdinary (V E he))

include a hv in
theorem sample {y w : ℂ} {n : ℕ} (hy : InStrip h y) (hw : InStrip h w)
    (he : point h w + n*h = point h y + 1) :
    ∃ M : ℂ → Mat, Regular M ∧ ∀ (E : ℝ) (hp : -1 < E)
      (E' : ℝ) (s t : ℂ) (X : Mat), Standard (C E hp).D.F (V E hp) E' s t X →
        M E * inBasis (C E hp).D.F (V E hp) X (point h 0) =
          inBasis (C E hp).D.F (V E hp) X (point h 0) *
            (transfer E' s t (project h (point h y)))ᵀ := by
  obtain ⟨A,ha,ga,ea⟩ := a y hy.1 hy.2.1 hy.2.2
  obtain ⟨B,hb,gb,eb⟩ := a w hw.1 hw.2.1 hw.2.2
  refine ⟨_,(((Regular.of_bound ha ga).adjugate).mul (block_regular h (point h w) n)).mul
    (Regular.of_bound hb gb),fun E hp E' s t X p => ?_⟩
  rw [ea E hp,eb E hp]
  exact right_sample (hv E hp) p he

include a hv in
/-- No complex-parameter Laurent theorem: the two real-slice
identities alone identify the analytic determinant as the height. -/
theorem height (hh : 0 < h) :
    ∃ g : ℂ → ℂ, Growth g ∧ ∀ (E : ℝ) (hp : -1 < E)
      (E' : ℝ) (s t : ℂ) (X : Mat), Standard (C E hp).D.F (V E hp) E' s t X →
        g E = -(t^2) := by
  obtain ⟨_,y,_,hy,hw,hy',he⟩ := pair hh (x := 0) (by simpa using hh.le)
  obtain ⟨_,u,_,hu,hv',hu',he'⟩ := pair hh (x := h) (abs_of_pos hh).le
  obtain ⟨M,hm,em⟩ := a.sample hv hy hw he
  obtain ⟨N,hn,en⟩ := a.sample hv hu hv' he'
  let T := project h (point h y)
  let U := project h (point h u)
  refine ⟨_,((hm.sub hn).det.neg.div_const ((T-U)*(T⁻¹-U⁻¹))),fun E hp E' s t X p => ?_⟩
  exact difference (p.inv_basis _) (em E hp E' s t X p) (en E hp E' s t X p)
    (phases hh hy' hu')

end Family

end CriticalAMO.Monodromy.HarperAnchors
