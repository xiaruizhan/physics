module

public import AA_W1Transitions
public import AA_W1Injective
public import AA_ExteriorBranch
import Mathlib.Tactic.LinearCombination

/-! # Fibers of the finite unoriented surface and the signed cell -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding.Decode
open Set Real RotationJet LabelLattice PlaneWind
open Monodromy (Point)
open Monodromy.Exterior (coord)
open RealUpper (Surface)
open Complex (I)
open scoped ComplexConjugate

variable {h : ℝ} {p q : Point}

def flip (p : Point) : Point :=
  ⟨p.e,-p.s,-p.k,by simp [p.phase_unit],by
    have he := p.surface
    simp [Surface] at he ⊢
    exact he⟩

def J (p : Point) : Point :=
  ⟨-p.e,-p.s,p.k,by simp [p.phase_unit],by
    have he := p.surface
    simp [Surface] at he ⊢
    exact he⟩

theorem flip_coord (p : Point) : coord (flip p) = coord p := by simp [coord,flip]

theorem eq_of_fields (he : p.e = q.e) (hs : p.s = q.s) (hk : p.k = q.k) : p = q := by
  cases p
  cases q
  congr

theorem coord_eq_iff : coord p = coord q ↔ p = q ∨ p = flip q := by
  constructor
  · intro he
    have he' : p.e = q.e := congrArg Prod.snd he
    have hb : p.s*(I*p.k) = q.s*(I*q.k) := congrArg Prod.fst he
    have hk : |p.k| = |q.k| := by
      simpa [norm_mul,p.phase_unit,q.phase_unit] using congrArg norm hb
    by_cases h₀ : p.k = 0
    · have h₁ : q.k = 0 := abs_eq_zero.mp (hk.symm.trans (by simp [h₀]))
      have a := p.surface
      have b := q.surface
      simp [Surface,h₀,h₁] at a b
      have hsq : p.s ^ 2 = q.s ^ 2 := by linear_combination a - b
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hs|hs
      · exact .inl (eq_of_fields he' hs (h₀.trans h₁.symm))
      exact .inr (eq_of_fields he' hs (by simp [flip,h₀,h₁]))
    have hn : I*p.k ≠ 0 := by simp [h₀]
    rcases abs_eq_abs.mp hk with h₁|h₁
    · have hs : p.s = q.s := mul_right_cancel₀ hn (by rwa [← h₁] at hb)
      exact .inl (eq_of_fields he' hs h₁)
    have hk' : q.k = -p.k := by rw [h₁,neg_neg]
    have hs : p.s = -q.s := by
      rw [hk',Complex.ofReal_neg,mul_neg,mul_neg,← neg_mul] at hb
      exact mul_right_cancel₀ hn hb
    exact .inr (eq_of_fields he' hs h₁)
  rintro (rfl | rfl)
  · rfl
  exact flip_coord _

theorem pos_flip' (h : ℝ) (p : Point) : same (pos h (flip p)) (-(pos h p)) :=
  pos_flip (p:=p) (q:=flip p) rfl rfl rfl

theorem coord_iff (h : ℝ) : coord p = coord q ↔
    same (pos h p) (pos h q) ∨ same (pos h p) (-(pos h q)) := by
  rw [coord_eq_iff]
  simp only [same_iff, ← same_iff.mp (pos_flip' h q)]
  exact or_congr
    ⟨fun e => by rw [e],fun e => pos_inj (same_iff.mpr e)⟩
    ⟨fun e => by rw [e],fun e => pos_inj (same_iff.mpr e)⟩

theorem cell_of_sign (hk : |p.k| ≤ 1) (hs : 0 ≤ (u h p).re) :
    pos h p ∈ cell := by
  have hsign : signX h p = xi h p := ite_eq_left hs
  refine ⟨show signX h p ∈ Icc (0:ℝ) 1 by rw [hsign]; exact xi_mem h p,height_small hk,?_⟩
  intro hy
  have h₀ : p.k = 0 := by
    rw [← coupling_height p.k,show height p.k = 0 from hy]
    simp [coupling]
  have hn : (u h p).re ≠ 0 := by
    have hm := E_im h p
    rw [h₀] at hm
    simp at hm
    have he : (u h p).re ^ 2 + (u h p).im ^ 2 = 1 := by
      rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,u_unit,one_pow]
    intro e
    simp [e,hm] at he
  have hx := mt xi_seam_iff.mpr hn
  change signX h p ∈ Ioo (0:ℝ) 1
  rw [hsign]
  exact ⟨(xi_mem h p).1.lt_of_ne (fun e => hx (.inl e.symm)),
    (xi_mem h p).2.lt_of_ne (fun e => hx (.inr e))⟩

theorem point_pos (hp : pos h p ∈ cell) : point h (pos h p) hp = p :=
  pos_inj (h:=h) (same_iff.mpr (by rw [pos_point hp]))

theorem cell_or_J (h : ℝ) (hk : |p.k| ≤ 1) : pos h p ∈ cell ∨ pos h (J p) ∈ cell := by
  rcases le_total 0 (u h p).re with hs|hs
  · exact .inl (cell_of_sign hk hs)
  right
  apply cell_of_sign (p:=J p) hk
  have hu : u h (J p) = -u h p := by simp [u,J,neg_div]
  rw [hu,Complex.neg_re]
  exact neg_nonneg.mpr hs

/-- A signed point with prescribed phase and nonzero coupling. -/
def fromPhase (s : ℂ) (k : ℝ) (hs : ‖s‖ = 1) (hk : k ≠ 0) : Point :=
  ⟨-(2*(1+k^2)*s.im)/k,s,k,hs,by
    have hu : s.re ^ 2 + s.im ^ 2 = 1 := by
      rw [sq,sq,← Complex.normSq_apply,← Complex.sq_norm,hs,one_pow]
    have h := (Energy.unit_pair hu).2
    rw [Complex.re_add_im] at h
    rw [Surface,h,mul_pow,Complex.I_sq]
    push_cast
    field_simp
    ring⟩

def D (h : ℝ) (p : Point) (hk : p.k ≠ 0) : Point :=
  fromPhase (Angle.phase (π*h) / p.s) (-p.k⁻¹)
    (by rw [norm_div,Angle.phase,Circle.norm_coe,p.phase_unit,div_one])
    (by simp [hk])

theorem D_pos (h : ℝ) (hk : p.k ≠ 0) :
    same (pos h (D h p hk)) (pos h p + embed (0,1)) := pos_reciprocal hk rfl rfl

theorem J_pos (h : ℝ) (p : Point) :
    same (pos h (J p)) (pos h p + embed (1,0)) := pos_J rfl rfl rfl

theorem D_coord (h : ℝ) (hk : p.k ≠ 0) :
    (coord (D h p hk)).1 = Angle.phase (π*h)/(coord p).1 := by
  change Angle.phase (π*h)/p.s * (I * (↑(-p.k⁻¹) : ℂ)) =
    Angle.phase (π*h)/(p.s * (I*p.k))
  rw [Complex.ofReal_neg,Complex.ofReal_inv,div_eq_mul_inv,div_eq_mul_inv,
    mul_inv,mul_inv,Complex.inv_I]
  ring

end CriticalAMO.Winding.Decode
