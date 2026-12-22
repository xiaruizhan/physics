module

public import AA_OrdinaryRigidityCap
public import AA_ChartTransitionOrdinary
public import AA_TransferGrid

/-! # Input uniqueness for two constructed ordinary outputs (Frame §4)

The right bases may be different complex invertible matrices. The
intrinsic input is the pair (st,e), including the full Harper line.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Monodromy.OrdinaryRigidity
open Matrix Filter SmoothCylinder RealUpper
open Tangent (Mat)
open Complex (I)
open CriticalAMO.Frame (transfer compare_inputs recover)
open SmoothCylinder.Frame.Ordinary (output lifted_shift)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {h e k e' k' : ℝ} {s s' : ℂ}
    {c : Construction h e s k} {d : Construction h e' s' k'}
    {W V : ℂ → Mat} {X Y : Mat}

theorem compare (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hx : Matches c d W V X) (z : ℂ) :
    realTransfer e s k z * X = X * realTransfer e' s' k' z := by
  obtain ⟨R,⟨top⟩,⟨bot⟩⟩ := both_caps hh hc hd hx
  let A := c.D.F.lift W
  let B := d.D.F.lift V
  have ha : Differentiable ℂ (fun w => A w * X) :=
    entire_mul (hc.lifted_entire c.N) (differentiable_const X)
  have hb : Differentiable ℂ (fun w => (B w)⁻¹) :=
    entire_inv (hd.lifted_entire d.N) hd.lifted_det
  have hz := compare_inputs (R := R) (h := (h : ℂ))
    (A := fun w => A w * X) (B := B) (J := fun w => (B w)⁻¹) (C := cmp A B X)
    (P := fun w => output d.D.F V (project h w))
    (M := realTransfer e s k) (N := realTransfer e' s' k')
    (fun w => mul_nonsing_inv _ (by simp [B,hd.lifted_det]))
    (fun w => by rw [cmp,mul_assoc,nonsing_inv_mul _ (by simp [B,hd.lifted_det]),mul_one])
    (fun w => by
      unfold A
      rw [hc.unit_shift c.N, mul_assoc,hx _ (project_ne _ _),mul_assoc])
    (hd.unit_shift d.N)
    (fun w => by unfold A; rw [lifted_shift c.N,mul_assoc])
    (lifted_shift d.N V) (entire_iff.mp (entire_mul ha hb)) top bot z
  have h₀ : cmp A B X 0 = X := by
    simp [cmp,A,B,SmoothCylinder.Frame.lift,project_exp,hc.base,hd.base]
  rwa [h₀] at hz

theorem read_real (hX : X.det ≠ 0)
    (h : ∀ z, realTransfer e s k z * X = X * realTransfer e' s' k' z) :
    (s*(I*k),e) = (s'*(I*k'),e') := by
  let Y := base k * X * (base k')⁻¹
  have hy : IsUnit Y.det := by
    rw [isUnit_iff_ne_zero]
    simp [Y,det_mul,(base_unit k).ne_zero,(base_unit k').ne_zero,hX]
  have he (z : ℂ) : raw e s k z * Y = Y * raw e' s' k' z := by
    have hx := congrArg (fun T : Mat => base k * T * (base k')⁻¹) (h z)
    rw [← mul_assoc,base_transfer] at hx
    simp only [Y,mul_assoc,realTransfer] at hx ⊢
    rw [mul_nonsing_inv _ (base_unit k'),mul_one] at hx
    exact hx
  have ht : 1 - (I*(k : ℂ))^2 ≠ 0 := by
    rw [← ConePositive.r_sq]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (ConePositive.r_pos k).ne')
  have hc (ξ : ℂ) (hξ : ξ ≠ 0) :
      transfer e s (I*k) ξ * Y = Y * transfer e' s' (I*k') ξ := by
    obtain ⟨z,rfl⟩ : ∃ z, GaussianEnd.phase z = ξ :=
      ⟨_,by simpa [project] using project_sheet (h := 1) one_ne_zero hξ hξ⟩
    exact he z
  obtain ⟨ha,hb⟩ := recover ht (nonsing_inv_mul _ hy) (mul_nonsing_inv _ hy) hc
  exact Prod.ext hb (Complex.ofReal_injective ha)

theorem unique (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hX : X.det ≠ 0) (hx : Matches c d W V X) :
    (s*(I*k),e) = (s'*(I*k'),e') :=
  read_real hX (compare hh hc hd hx)

open ChartTransition (inBasis Standard)

variable {P Q : ℂ → Mat} {Z : Mat}

theorem output_basis (hc : c.IsOrdinary W)
    (hp : ∀ z, inBasis c.D.F W X (z+1) = inBasis c.D.F W X z * P z) (z : ℂ) :
    output c.D.F W (project h z) * X = X * P z := by
  have he := congrArg (fun U : Mat => (c.D.F.lift W z)⁻¹ * U) (hp z)
  simpa only [inBasis,hc.unit_shift c.N,← mul_assoc,
    nonsing_inv_mul _ (by simp [hc.lifted_det] : IsUnit (c.D.F.lift W z).det),one_mul] using he

theorem common_intertwiner (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) (hZ : Z.det ≠ 0)
    (hp : ∀ z, inBasis c.D.F W X (z+1) = inBasis c.D.F W X z * P z)
    (hq : ∀ z, inBasis d.D.F V Y (z+1) = inBasis d.D.F V Y z * Q z)
    (hz : ∀ z, P z * Z = Z * Q z) :
    (s*(I*k),e) = (s'*(I*k'),e') := by
  refine unique hh hc hd (X := X * Z * Y⁻¹) (by simp [det_mul,hX,hY,hZ]) ?_
  intro t ht
  obtain ⟨z,rfl⟩ : ∃ z, project h z = t := ⟨_,project_sheet hh.ne' ht ht⟩
  have hu := isUnit_iff_ne_zero.mpr hY
  have ha : Q z * Y⁻¹ = Y⁻¹ * output d.D.F V (project h z) := by
    have he := congrArg (fun T : Mat => Y⁻¹ * T * Y⁻¹) (output_basis hd hq z)
    rw [← mul_assoc Y⁻¹ Y,nonsing_inv_mul _ hu,one_mul,mul_assoc,mul_assoc,
      mul_nonsing_inv _ hu,mul_one] at he
    exact he.symm
  rw [← mul_assoc,← mul_assoc,output_basis hc hp z,mul_assoc X, hz]
  simp only [mul_assoc,ha]

/-- Ordinary outputs aligned by independent constant right bases. -/
theorem common_right (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0)
    (hp : ∀ z, inBasis c.D.F W X (z+1) = inBasis c.D.F W X z * P z)
    (hq : ∀ z, inBasis d.D.F V Y (z+1) = inBasis d.D.F V Y z * P z) :
    (s*(I*k),e) = (s'*(I*k'),e') :=
  common_intertwiner hh hc hd hX hY (Z := 1) (by simp) hp hq (by simp)

variable {E E' : ℝ} {u t u' t' : ℂ}

private theorem same_sign_or_opposite
    (p : Standard c.D.F W E u t X) (q : Standard d.D.F V E' u' t' Y)
    (hb : u*t = u'*t') : (u = u' ∧ t = t') ∨ (u = -u' ∧ t = -t') := by
  have ht : ‖t‖ = ‖t'‖ := by simpa [norm_mul,p.unit,q.unit] using congrArg norm hb
  by_cases hz : t' = 0
  · have hz' : t = 0 := norm_eq_zero.mp (by simp [ht,hz])
    exact .inl ⟨(p.sign hz').trans (q.sign hz).symm,hz'.trans hz.symm⟩
  have hs : t^2 = t'^2 := by
    have ha := Complex.mul_conj' t
    have hd := Complex.mul_conj' t'
    rw [p.conjugate,ht,mul_neg,← sq] at ha
    rw [q.conjugate,mul_neg,← sq] at hd
    exact neg_injective (ha.trans hd.symm)
  rcases eq_or_eq_neg_of_sq_eq_sq t t' hs with he|he
  · rw [he] at hb
    exact .inl ⟨mul_right_cancel₀ hz hb,he⟩
  · rw [he,mul_neg,neg_eq_iff_eq_neg] at hb
    exact .inr ⟨mul_right_cancel₀ hz (by rw [neg_mul]; exact hb),he⟩

/-- The output is an intrinsic point, not a particular signed
representative (u,t). Simultaneous negation only changes the basis. -/
theorem standard_unique (hh : 0 < h) (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (p : Standard c.D.F W E u t X) (q : Standard d.D.F V E' u' t' Y)
    (he : (u*t,E) = (u'*t',E')) : (s*(I*k),e) = (s'*(I*k'),e') := by
  obtain ⟨hb,rfl⟩ := Prod.mk.inj he
  rcases same_sign_or_opposite p q hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact common_right hh hc hd p.inv q.inv p.output q.output
  · let Z : Mat := !![1,0;0,-1]
    refine common_intertwiner hh hc hd p.inv q.inv (Z := Z)
      (by simp [Z,det_fin_two]) p.output q.output ?_
    intro z
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z,transfer,Tangent.c0,Tangent.p0,Tangent.q0,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

section RealAxis

private theorem real_ext {A B : ℂ → Mat} (ha : Differentiable ℂ A)
    (hb : Differentiable ℂ B) (he : ∀ y : ℝ, A y = B y) : A = B := by
  have ht : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact Complex.ofReal_ne_zero.mpr hy
  apply AnalyticOnNhd.eq_of_frequently_eq (z₀ := (0 : ℂ))
    (fun z _ => ha.analyticAt z) (fun z _ => hb.analyticAt z)
  intro hn
  obtain ⟨x,hx⟩ := (ht.eventually hn).exists
  exact hx (he x)

def rightMap (c : Construction h e s k) (W : ℂ → Mat) (X : Mat) (z : ℂ) :=
  X⁻¹ * output c.D.F W (project h z) * X

theorem rightMap_entire (hc : c.IsOrdinary W) (X : Mat) :
    Differentiable ℂ (rightMap c W X) := by
  have ha := hc.lifted_entire c.N
  unfold rightMap
  simp only [hc.output_project c.N]
  exact entire_mul (entire_mul (differentiable_const _)
    (entire_mul (entire_inv ha hc.lifted_det)
      (ha.comp (show Differentiable ℂ (fun z : ℂ => z+1) by fun_prop))))
    (differentiable_const _)

theorem rightMap_shift (hc : c.IsOrdinary W) (hx : X.det ≠ 0) (z : ℂ) :
    inBasis c.D.F W X (z+1) = inBasis c.D.F W X z * rightMap c W X z := by
  simp only [inBasis,rightMap,hc.unit_shift c.N,mul_assoc,
    ← mul_assoc X X⁻¹, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx),one_mul]

variable {N : ℂ → Mat}

theorem grid_cancel (hc : c.IsOrdinary W) (hx : X.det ≠ 0)
    (G : Grid h (raw e s k) N)
    (ha : ∀ y : ℝ, G.A y = base k * inBasis c.D.F W X y) (y : ℝ) :
    rightMap c W X y * N ((y/h + G.δ : ℝ) : ℂ) = 1 := by
  have hs : G.A (y+1) = G.A y * rightMap c W X y := by
    rw [ha,ha,Complex.ofReal_add,Complex.ofReal_one,rightMap_shift hc hx,mul_assoc]
  have he := congrArg (fun T : Mat => (G.A y)⁻¹ * T) (G.output y)
  simpa only [hs,← mul_assoc,nonsing_inv_mul _ (G.unit y),one_mul] using he

/-- The two given grids must be the ordinary lifts in their chosen
bases. After aligning the origin of the output phase, agreement of the
two grid laws on the real axis suffices. No analytic hypothesis on N
is needed: it is the two constructed right maps that are entire. -/
theorem grid_unique (hc : c.IsOrdinary W) (hd : d.IsOrdinary V)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0)
    (G : Grid h (raw e s k) N) (H : Grid h (raw e' s' k') N)
    (ha : ∀ y : ℝ, G.A y = base k * inBasis c.D.F W X y)
    (hb : ∀ y : ℝ, H.A y = base k' * inBasis d.D.F V Y y) (hδ : G.δ = H.δ) :
    (s*(I*k),e) = (s'*(I*k'),e') := by
  have he : rightMap c W X = rightMap d V Y := by
    apply real_ext (rightMap_entire hc X) (rightMap_entire hd Y)
    intro y
    have h₁ := grid_cancel hc hx G ha y
    rw [hδ] at h₁
    exact Matrix.left_inv_eq_left_inv h₁ (grid_cancel hd hy H hb y)
  exact common_right G.positive hc hd hx hy (rightMap_shift hc hx)
    (by rw [he]; exact rightMap_shift hd hy)

end RealAxis

end CriticalAMO.Monodromy.OrdinaryRigidity
