module

public import AA_MonodromyCharts
public import AA_NormalForm

/-! # Pointwise renormalization with a constant basis and an allowed phase

The statement uses the original (unconjugated) Laurent family on both
sides. All identities hold on the entire complex logarithmic cover.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy
open Matrix Filter MeasureTheory
open Tangent (Mat)
open RealUpper SmoothCylinder GaussianEnd
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise Real
open Complex (I)

variable {h e k : ℝ} {s : ℂ} {M N B : ℂ → Mat} {A P Q X : Mat} {E : ℝ} {D : ℂ}

def Step (h : ℝ) (M N : ℂ → Mat) : Prop :=
  ∃ (B : ℂ → Mat) (ε : ℂ) (δ : ℝ) (D : ℂ), (ε = 1 ∨ ε = -1) ∧ D ≠ 0 ∧
    Differentiable ℂ B ∧ (∀ z, (B z).det = D) ∧
    (∀ z, B (z+h) = ε • (M z * B z)) ∧
    ∀ z, B (z+1) = B z * (N (z/h + δ))ᵀ

theorem Step.input_basis (H : Step h (realTransfer e s k) N) :
    Step h (raw e s k) N := by
  obtain ⟨B,ε,δ,D,hε,hD,hb,hd,hi,ho⟩ := H
  refine ⟨fun z => base k * B z,ε,δ,(base k).det * D,hε,
    mul_ne_zero (base_unit k).ne_zero hD,entire_mul (differentiable_const _) hb,
    fun z => by rw [det_mul,hd],fun z => ?_,fun z => ?_⟩
  · dsimp only
    rw [hi,mul_smul_comm,← mul_assoc,base_transfer,mul_assoc]
  · dsimp only
    rw [ho,mul_assoc]

theorem intertwine_right {U V : Mat} (hx : X.det ≠ 0) (he : U * X = X * V) :
    Uᵀ * (Xᵀ)⁻¹ = (Xᵀ)⁻¹ * Vᵀ := by
  have h := congrArg Matrix.transpose he
  simp only [transpose_mul] at h
  have hu : IsUnit Xᵀ.det := by rw [det_transpose,isUnit_iff_ne_zero]; exact hx
  calc
    _ = (Xᵀ)⁻¹ * ((Xᵀ * Uᵀ) * (Xᵀ)⁻¹) := by
      rw [← mul_assoc,← mul_assoc,nonsing_inv_mul _ hu,one_mul]
    _ = _ := by rw [h,mul_assoc Vᵀ,mul_nonsing_inv _ hu,mul_one]

def HasStep (h : ℝ) (M : ℂ → Mat) : Prop :=
  ∃ (e : ℝ) (s : ℂ) (k : ℝ), ‖s‖ = 1 ∧ Surface e s k ∧ (k = 0 → s = -1) ∧
    Step h M (raw e s k)

theorem FirstSolution.hasStep (S : FirstSolution h M B A P Q) : HasStep h M := by
  obtain ⟨e,s,t,X,hx,hs,ht,h₀,he,ho⟩ := S.data.transfer
  have ht' : t = I * t.im := by apply Complex.ext <;> simp [ht]
  have he' : Surface e s t.im := by
    unfold Surface
    rwa [← ht']
  refine ⟨e,s,t.im,hs,he',fun ht₀ => h₀ (by rw [ht',ht₀]; simp),fun z => B z * (Xᵀ)⁻¹,
    1,0,(Xᵀ)⁻¹.det,.inl rfl,by simp [hx],entire_mul S.entire (differentiable_const _),
    fun z => by rw [det_mul,S.det,one_mul],fun z => ?_,fun z => ?_⟩
  · dsimp only
    rw [S.input,mul_assoc,one_smul]
  · dsimp only
    rw [S.output,Complex.ofReal_zero,add_zero,mul_assoc,
      intertwine_right hx (ho (project h z)),mul_assoc,raw,← ht']
    rfl

theorem shifted_phase (h : ℝ) (z : ℂ) :
    phase (z/h + ((-1/(2*h) : ℝ) : ℂ)) = project h z / half h 1 := by
  rw [project,phase,phase,half,← Complex.exp_sub]
  congr 1
  push_cast
  ring

theorem anti_output (E h : ℝ) (z : ℂ) :
    FrameSection.Translation.harperMatrix E (half h 1) (project h z) =
      (raw E (-1) 0 (z/h + ((-1/(2*h) : ℝ) : ℂ)))ᵀ := by
  unfold raw
  rw [shifted_phase]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [FrameSection.Translation.harperMatrix,LaurentEnd.transfer,
      ConePairing.laurent,Tangent.c0,Tangent.p0,Tangent.q0]
  ring

theorem anti_hasStep (S : AntiSolution h M B E D) : HasStep h M := by
  refine ⟨E,-1,0,by simp,by simp [Surface],fun _ => rfl,B,-1,-1/(2*h),D,
    .inr rfl,S.det_ne,fun z => (S.entire z).differentiableAt,S.det,fun z => ?_,fun z => ?_⟩
  · rw [S.input,neg_mul,neg_one_smul]
  · rw [S.output,anti_output]

theorem step (hs : ‖s‖ = 1) (he : Surface e s k) (hh : 0 < h)
    (hd : Gauss.SmallDivisor h) : HasStep h (raw e s k) := by
  have ha : HasStep h (realTransfer e s k) := by
    rcases charts hs he hh hd with ⟨_,_,_,_,f⟩ | ⟨_,_,_,g⟩
    · exact f.hasStep
    · exact anti_hasStep g
  obtain ⟨e',s',k',hs',he',hk',u⟩ := ha
  exact ⟨e',s',k',hs',he',hk',u.input_basis⟩

theorem ae_step : ∀ᵐ x ∂frequencies, ∀ i : ℕ, ∀ (e : ℝ) (s : ℂ) (k : ℝ),
    ‖s‖ = 1 → Surface e s k → HasStep (Gauss.step^[i] x) (raw e s k) :=
  ae_good_tails.mono fun _ hx i _ _ _ hs he => step hs he (hx i).1 (hx i).2

end CriticalAMO.Monodromy
