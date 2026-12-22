module

public import AA_PhaseWinding
public import AA_RealUpper

/-! # The winding inequality for the actual real Laurent transfer

The real conjugacy has input midpoint determinant `1+k²`. A half-period
changes the signs of both Laurent terms. Reality and unimodularity of
the right transfer follow directly from the lifted frame equation.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix GaussianEnd SmoothCylinder
open Tangent (Mat c0)
open RealUpper (base realTransfer Surface)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {h e k : ℝ} {s : ℂ} {C P Q : Mat} {B : ℂ → Mat}

theorem phase_half (z : ℂ) : phase (z+1/2) = -phase z := by
  have he : 2 * (π : ℂ) * (z+1/2) * I = π * I + 2 * π * z * I := by ring
  rw [phase,he,Complex.exp_add,Complex.exp_pi_mul_I,neg_one_mul,phase]

theorem project_half (hh : h ≠ 0) (z : ℂ) :
    project h (z+h/2) = -project h z := by
  have hn : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have he : (z+h/2) / h = z/h + 1/2 := by field_simp
  rw [project,he,phase_half,project]

theorem half_laurent (C P Q : Mat) (t : ℂ) :
    C - (-t) • P - (-t)⁻¹ • Q = (2 : ℂ) • C - (C - t • P - t⁻¹ • Q) := by
  rw [inv_neg,neg_smul,neg_smul,two_smul]
  abel

def midpoint (e : ℝ) (s : ℂ) (k : ℝ) : Mat := (base k)⁻¹ * c0 e s (I*k) * base k

theorem transfer_half (e : ℝ) (s : ℂ) (k : ℝ) (z : ℂ) :
    realTransfer e s k (z+1/2) = (2 : ℂ) • midpoint e s k - realTransfer e s k z := by
  simp only [realTransfer,RealUpper.raw,LaurentEnd.transfer,ConePairing.laurent,id_eq,
    phase_half,half_laurent,midpoint,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]

theorem midpoint_det (he : Surface e s k) : (midpoint e s k).det = (1+k^2 : ℝ) := by
  have h₀ : (c0 e s (I*k)).det = ((1+k^2 : ℝ) : ℂ) := by
    simp [c0,det_fin_two]
    unfold Surface at he
    linear_combination he - (k:ℂ)^2 * Complex.I_sq
  rw [midpoint,det_mul,det_mul,h₀,det_nonsing_inv,Ring.inverse_eq_inv]
  have hn := (RealUpper.base_unit k).ne_zero
  field_simp

theorem IsReal.of_map {A : Mat} (ha : A.map (starRingEnd ℂ) = A) : IsReal A :=
  fun i j => congrArg (fun N : Mat => N i j) ha

theorem IsReal.of_half {F : ℝ → Mat} {A : Mat} (hr : ∀ x, IsReal (F x))
    (hp : Half h A F) : IsReal A := by
  intro i j
  have h₀ := hr 0 i j
  have h₁ := hr (0+h/2) i j
  rw [hp 0,two_smul,Matrix.sub_apply,Matrix.add_apply,map_sub,map_add,h₀] at h₁
  linear_combination h₁/2

private theorem real_right {F N : ℝ → Mat}
    (hb : ∀ x, (F x).map (starRingEnd ℂ) = F x)
    (hd : ∀ x, (F x).det = 1) (hr : ∀ x, F (x+1) = F x * N x) (x : ℝ) :
    IsReal (N x) := by
  have he := hb (x+1)
  rw [hr x,Matrix.map_mul,hb x] at he
  apply IsReal.of_map
  have h := congrArg (fun A : Mat => (F x)⁻¹ * A) he
  simpa only [← mul_assoc,nonsing_inv_mul _ (show IsUnit (F x).det by simp [hd]),
    one_mul] using h

/-- The unit shift is the right multiplier in the ordinary chart. Its
constant term must have determinant at least one. The realness of that
constant also follows from the same half-period identity. -/
theorem transfer_det_ge_one (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (hb : Differentiable ℂ B) (hd : ∀ z, (B z).det = 1)
    (hreal : ∀ z, (B (conj z)).map (starRingEnd ℂ) = B z)
    (hl : ∀ z, B (z+h) = realTransfer e s k z * B z)
    (hr : ∀ z, B (z+1) = B z * (C - project h z • P - (project h z)⁻¹ • Q)) :
    1 ≤ C.det.re := by
  let M (x : ℝ) := realTransfer e s k x
  let N (x : ℝ) := C - project h x • P - (project h x)⁻¹ • Q
  let F (x : ℝ) := B x
  have cm : Continuous M := (RealUpper.entire e s k).continuous.comp Complex.continuous_ofReal
  have cf : Continuous F := hb.continuous.comp Complex.continuous_ofReal
  have cn : Continuous N := by
    have hp : Continuous (fun x : ℝ => project h x) :=
      (continuous_iff_continuousAt.mpr (fun z => (project_analytic h z).continuousAt)).comp
        Complex.continuous_ofReal
    exact (continuous_const.sub (hp.smul continuous_const)).sub
      ((hp.inv₀ (fun _ => project_ne _ _)).smul continuous_const)
  have rm (x) : IsReal (M x) :=
    IsReal.of_map (by simpa [M] using RealUpper.real hs he x)
  have rf (x) : (F x).map (starRingEnd ℂ) = F x := by simpa [F] using hreal x
  have df (x) : (F x).det = 1 := hd _
  have hl' (x) : F (x+h) = M x * F x := by simpa [F,M] using hl x
  have hr' (x) : F (x+1) = F x * N x := by simpa [F,N] using hr x
  have rn := real_right rf df hr'
  have dm (x) : (M x).det = 1 := by
    have h₀ := df (x+h)
    rwa [hl',det_mul,df,mul_one] at h₀
  have dn (x) : (N x).det = 1 := by
    have h₀ := df (x+1)
    rwa [hr',det_mul,df,one_mul] at h₀
  have hm : Half 1 (midpoint e s k) M := by
    intro x
    simpa [M] using transfer_half e s k x
  have hn : Half h C N := by
    intro x
    simp only [N,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_ofNat,project_half hh.ne',
      half_laurent]
  refine center_det_ge_one cm cn cf rm rn (fun x => IsReal.of_map (rf x))
    (IsReal.of_half rm hm) (IsReal.of_half rn hn) dm dn df hm hn hl' hr' ?_
  rw [midpoint_det he,Complex.ofReal_re]
  positivity

end CriticalAMO.RealWinding
