module

public import AA_WindingRate

/-! # The two orientation signs in the rotation scaling law (W5) -/

@[expose] public section
noncomputable section
namespace CriticalAMO.RealWinding
open Matrix Complex Winding intervalIntegral
open Tangent (Mat)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

variable {h α : ℝ} {B : ℝ → Mat}

theorem neg_mean {b : ℝ → ℝ} {d T U : ℝ} (hb : MeanStep b d T U) :
    MeanStep (fun x => -b x) d T (-U) := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,fun n => ?_⟩
  obtain ⟨u,hu,hp,h₁,h₂⟩ := hC n
  refine ⟨fun x => -u x,hu.neg,fun x => congrArg Neg.neg (hp x),?_,?_⟩
  · intro x
    convert (abs_neg _).trans_le (h₁ x) using 2
    ring
  · rw [integral_neg]
    convert (abs_neg _).trans_le h₂ using 2
    ring

theorem rate_left (M : Loop) {P : ℝ → Lift} (ca : Continuous (fun x => (P x).A))
    (cl : Continuous (fun x => (P x).l))
    (hl : ∀ x, Signed (P (x+h)).A ((M x).A * (P x).A)) :
    ∃ a : ℤ, MeanStep (fun x => (P x).l.im) h 1 (M.U h + a*π) := by
  simpa only [div_one] using M.left_mean (d:=h) (T:=1) (α:=0) ca cl (by simpa using hl)

theorem scale_flip (hh : 0 < h) (M N : Loop) {B : ℝ → Mat}
    (cb : Continuous B) (hb : ∀ x, Direct (B x))
    (hl : ∀ x, Signed (B (x+h)) ((M x).A * B x))
    (hr : ∀ x, Signed (B (x+1)) (B x * flip (N (x/h+α)).A)) :
    ∃ a b : ℤ, M.U h + a*π = h*(N.U (Int.fract (1/h)) + b*π) := by
  obtain ⟨l,cl,el⟩ := log_exists (lin_cont.comp cb) (fun x => (hb x).ne)
  let P (x : ℝ) : Lift := ⟨B x,hb x,l x,el x⟩
  obtain ⟨a,ha⟩ := rate_left M (P:=P) cb cl hl
  have hr' (x : ℝ) : Signed (P (x+1)).flip.A ((N (x/h+α)).A * (P x).flip.A) := by
    have ht := (hr x).flip
    rw [flip_mul,flip_flip] at ht
    exact ht
  obtain ⟨b,hb'⟩ := N.left_mean (B:=fun x => (P x).flip) (d:=1) (T:=h) (α:=α)
    (flip_cont.comp cb) cl hr'
  refine ⟨a,b,?_⟩
  rw [N.U_fract]
  exact mean_scale hh cl.im ha hb'

theorem scale_transpose (hh : 0 < h) (M N : Loop) {B : ℝ → Mat}
    (cb : Continuous B) (hb : ∀ x, Direct (B x))
    (hl : ∀ x, Signed (B (x+h)) ((M x).A * B x))
    (hr : ∀ x, Signed (B (x+1)) (B x * (N (x/h+α)).Aᵀ)) :
    ∃ a b : ℤ, M.U h + a*π = h*(-N.U (Int.fract (1/h)) + b*π) := by
  obtain ⟨l,cl,el⟩ := log_exists (lin_cont.comp cb) (fun x => (hb x).ne)
  let P (x : ℝ) : Lift := ⟨B x,hb x,l x,el x⟩
  obtain ⟨a,ha⟩ := rate_left M (P:=P) cb cl hl
  have hr' (x : ℝ) : Signed (P (x+1)).transpose.A ((N (x/h+α)).A * (P x).transpose.A) := by
    have ht := (hr x).transpose
    rw [transpose_mul,transpose_transpose] at ht
    exact ht
  obtain ⟨b,hb'⟩ := N.left_mean (B:=fun x => (P x).transpose) (d:=1) (T:=h) (α:=α)
    (by change Continuous (fun x => (B x)ᵀ); fun_prop) (by
      change Continuous (fun x => conj (l x)); fun_prop) hr'
  have hneg : MeanStep (fun x => -(l x).im) 1 h (N.U (1/h) + b*π) := by
    simpa only [P,Lift.transpose,conj_im] using hb'
  have he := mean_scale hh cl.im.neg (neg_mean ha) hneg
  refine ⟨a,-b,?_⟩
  rw [N.U_fract,Int.cast_neg]
  linarith

end CriticalAMO.RealWinding
