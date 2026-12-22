module

public import AA_ChartTransitionEnds
public import AA_MonodromyStep

/-! # Applying the chart test to the actual ordinary frame

The normalizing change of basis acts on the right by the inverse
transpose. Reflection to the lower cap is taken *before* this constant
basis change. We swap the two lower coordinates so that the pole is in
row zero, as in the definition of ChartSection.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.ChartTransition
open Matrix Filter FrameSection SmoothCylinder Monodromy
open SmoothCylinder.Frame.Ordinary (center residue polar)
open Tangent (Mat c0 p0 q0)
open CriticalAMO.Frame (transfer)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

variable {W V M : ℂ → Mat} {A P Q X Y : Mat} {i : Fin 2} {s t : ℂ}
  {h r R e k : ℝ} {F : SmoothCylinder.Frame h M}

theorem EndGerm.basis (hW : EndGerm i P W) (hX : X.det ≠ 0)
    (he : P * X = X * Q) : EndGerm i Q (fun w => W w * X) where
  analytic := RealUpper.analytic_matrix_mul hW.analytic analyticAt_const
  inv := by rw [det_mul]; exact mul_ne_zero hW.inv hX
  pole := by rw [mul_assoc,← he,← mul_assoc,hW.pole,mul_assoc]

def swap : Mat := !![0,1;1,0]

theorem swap_projection :
    swap * (coordinate 1 1 0).map (starRingEnd ℂ) = coordinate 0 1 0 * swap := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swap,coordinate,Matrix.mul_apply,Matrix.diagonal_apply]

def lower (W : ℂ → Mat) (w : ℂ) := swap * Reflected.mirror W w

theorem EndGerm.reflect (hW : EndGerm 1 Q W) :
    EndGerm 0 (Q.map (starRingEnd ℂ)) (lower W) where
  analytic := RealUpper.analytic_matrix_mul analyticAt_const
    (Reflected.mirror_analytic (by simpa using hW.analytic))
  inv := by
    have hu : (swap.det) ≠ 0 := by simp [swap,det_fin_two]
    rw [lower,det_mul]
    apply mul_ne_zero hu
    rw [show (Reflected.mirror W 0).det = conj (W 0).det by simp [Reflected.mirror,det_fin_two]]
    simpa using hW.inv
  pole := by
    simp only [lower,Reflected.mirror,map_zero,mul_assoc,← Matrix.map_mul,hW.pole]
    rw [Matrix.map_mul,← mul_assoc,swap_projection,mul_assoc]

theorem ordinary_top (N : F.Normalized r R) (p : F.Ordinary r R W) :
    EndGerm 1 (residue W) W where
  analytic := p.near_top N
  inv := (p.det _).trans_ne one_ne_zero
  pole := by
    have hp : polar 0 = coordinate 1 1 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [polar,coordinate]
    rw [residue,← mul_assoc,← mul_assoc,mul_nonsing_inv _ (by simp [p.det]),one_mul,hp]

theorem ordinary_bottom (N : F.Normalized r R) (p : F.Ordinary r R W)
    (hf : CriticalAMO.Frame.Framed (F.capped r R)) :
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), lower W w = swap * W w⁻¹ := by
  have ha : CriticalAMO.Frame.VolumeFrame (F.capped r R) :=
    fun z => .of_forall (F.capped_det r R z)
  filter_upwards [N.near_infty,self_mem_nhdsWithin] with w hw hn
  unfold lower
  congr 1
  ext i j
  obtain ⟨l,hl⟩ := p.columns_ne j
  have hx := hf.fixed ha N.reality (p.whole j) (p.whole l) hl
    (p.real_base N j) _ (inv_ne_zero (show w ≠ 0 from hn))
  change F.J _ _ = _ at hx
  rw [hw,show FrameWronskian.reflect w⁻¹ = conj w by simp [FrameWronskian.reflect]] at hx
  exact congrFun hx i

def inBasis (F : SmoothCylinder.Frame h M) (W : ℂ → Mat) (X : Mat) (z : ℂ) :=
  F.lift W z * X

/-- A single constant matrix gives both the standard right multiplier
and the two standard pole projections. No reality of X is needed. -/
structure Standard (F : SmoothCylinder.Frame h M) (W : ℂ → Mat)
    (E : ℝ) (s t : ℂ) (X : Mat) : Prop where
  inv : X.det ≠ 0
  unit : ‖s‖ = 1
  imaginary : t.re = 0
  sign : t = 0 → s = -1
  relation : (E : ℂ)*s*t + (1-t^2)*(s^2-1) = 0
  top : EndGerm 1 (q0 t)ᵀ (fun w => W w * X)
  bottom : EndGerm 0 (p0 t)ᵀ (fun w => lower W w * X)
  lower_eq : ∀ᶠ w in 𝓝[≠] (0 : ℂ), lower W w = swap * W w⁻¹
  entire : Differentiable ℂ (inBasis F W X)
  det : ∀ z, (inBasis F W X z).det = X.det
  input : ∀ z, inBasis F W X (z+h) = M z * inBasis F W X z
  output : ∀ z, inBasis F W X (z+1) = inBasis F W X z * (transfer E s t (project h z))ᵀ

theorem ordinary_standard {s₀ : ℂ} (hs : ‖s₀‖ = 1) (he : RealUpper.Surface e s₀ k)
    (hh : 0 < h) {F : SmoothCylinder.Frame h (RealUpper.realTransfer e s₀ k)}
    (N : F.Normalized r R) (hf : CriticalAMO.Frame.Framed (F.capped r R))
    (p : F.Ordinary r R W) :
    ∃ E s t X, Standard F W E s t X := by
  have sol := first_solution hs he hh N hf p
  obtain ⟨E,s,t,Y,hy,hA,hP,hQ,hs',ht,h₀,he'⟩ := sol.data.normal_form
  let X := (Yᵀ)⁻¹
  have hx : X.det ≠ 0 := by simp [X,hy]
  have hq : residue W * X = X * (q0 t)ᵀ := by
    simpa only [transpose_transpose] using intertwine_right hy hQ
  have hp : (residue W).map (starRingEnd ℂ) * X = X * (p0 t)ᵀ := by
    simpa only [transpose_transpose] using intertwine_right hy hP
  have htop := ordinary_top N p
  refine ⟨E,s,t,X,hx,hs',ht,h₀,he',htop.basis hx hq,htop.reflect.basis hx hp,
    ordinary_bottom N p hf,entire_mul sol.entire (differentiable_const _),
    fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [inBasis,det_mul,sol.det,one_mul]
  · rw [inBasis,sol.input,inBasis,mul_assoc]
  · have ho (w : ℂ) : ((center F W)ᵀ - w • ((residue W).map (starRingEnd ℂ))ᵀ -
        w⁻¹ • (residue W)ᵀ) * Y = Y * transfer E s t w := by
      simp only [transfer,sub_mul,smul_mul_assoc,hA,hP,hQ,mul_sub,mul_smul_comm]
    rw [inBasis,sol.output,inBasis,mul_assoc,show X = (Yᵀ)⁻¹ from rfl,
      intertwine_right hy (ho (project h z)),mul_assoc]

variable {K : ℂ → Mat} {c H : ℂ}

/-- A matrix, in the new cap coordinates, must extend invertibly at
the cap center, not merely have two regular columns. -/
def CapFrame (i : Fin 2) (W K : ℂ → Mat) : Prop :=
  ∃ G : ℂ → Mat, AnalyticAt ℂ G 0 ∧ (G 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), W w * K w = coordinate i w 1 * G w

theorem coordinate_det (i : Fin 2) (w : ℂ) : (coordinate i w 1).det = w := by
  fin_cases i <;> simp [coordinate]

theorem EndGerm.capFrame (hW : EndGerm i P W) (hK : AnalyticAt ℂ K 0)
    (hp : P * K 0 = 0) (hc : c ≠ 0) (hd : ∀ w, (K w).det = w*c) :
    CapFrame i W K := by
  have hs (j : Fin 2) : AtEnd i W (fun w => (K w).col j) := by
    have ha : AnalyticAt ℂ (fun w => (K w).col j) 0 := by
      apply AnalyticAt.pi (f := fun l w => K w l j)
      intro l
      exact (analyticAt_pi_iff (f := fun j w => K w l j)).mp
        ((analyticAt_pi_iff (f := fun l w => K w l)).mp hK l) j
    exact (hW.atEnd_iff ha).mpr (congrArg (fun A : Mat => A.col j) hp)
  choose g hg he using hs
  let G (w : ℂ) := Matrix.of (fun l j => g j w l)
  have hG : AnalyticAt ℂ G 0 := by
    apply AnalyticAt.pi (f := fun l w => G w l)
    intro l
    apply AnalyticAt.pi (f := fun j w => G w l j)
    intro j
    exact (analyticAt_pi_iff (f := fun l w => g j w l)).mp (hg j) l
  have h : ∀ᶠ w in 𝓝[≠] (0 : ℂ), W w * K w = coordinate i w 1 * G w := by
    filter_upwards [eventually_all.mpr he] with w hw
    ext l j
    exact congrFun (hw j) l
  refine ⟨G,hG,?_,h⟩
  have heq : (fun w => (G w).det) =ᶠ[𝓝[≠] (0 : ℂ)] fun w => (W w).det*c := by
    filter_upwards [h,self_mem_nhdsWithin] with w hw hn
    have ha := congrArg Matrix.det hw
    rw [det_mul,det_mul,hd,coordinate_det,mul_left_comm] at ha
    exact (mul_left_cancel₀ (show w ≠ 0 from hn) ha).symm
  have he₀ := tendsto_nhds_unique_of_eventuallyEq
    ((det_analytic hG).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((det_analytic hW.analytic).continuousAt.mul continuousAt_const).tendsto.mono_left
      nhdsWithin_le_nhds) heq
  exact he₀.trans_ne (mul_ne_zero hW.inv hc)

theorem CapFrame.basis (h : CapFrame i W K) (hX : X.det ≠ 0) :
    CapFrame i W (fun w => K w * X) := by
  obtain ⟨G,hG,h₀,he⟩ := h
  refine ⟨fun w => G w * X,RealUpper.analytic_matrix_mul hG analyticAt_const,
    by rw [det_mul]; exact mul_ne_zero h₀ hX,?_⟩
  filter_upwards [he] with w hw
  rw [← mul_assoc,hw,mul_assoc]

/-- Direct extension in the square-root gauges. The local square root
is τ at the top and τ⁻¹ at the bottom; either choice of sign works. -/
def RegularCap (i : Fin 2) (W A : ℂ → Mat) : Prop :=
  ∃ G : ℂ → Mat, AnalyticAt ℂ G 0 ∧ (G 0).det ≠ 0 ∧
    ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ y : ℂ, y^2 = w →
      coordinate i y⁻¹ y * (W w * A y) = G w

theorem CapFrame.regular (h : CapFrame i W K) (hK : ∀ y : ℂ, y ≠ 0 → y • V y = K (y^2)) :
    RegularCap i W V := by
  obtain ⟨G,hG,h₀,he⟩ := h
  refine ⟨G,hG,h₀,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with w hw hn y hy
  subst w
  have hne : y ≠ 0 := by
    intro h
    exact (show y^2 ≠ 0 from hn) (by simp [h])
  have hD : coordinate i y⁻¹ y * coordinate i (y^2) 1 = y • (1 : Mat) := by
    fin_cases i <;> ext j l <;> fin_cases j <;> fin_cases l <;>
      simp [coordinate,sq,hne]
  have hx := congrArg (fun A : Mat => coordinate i y⁻¹ y * A) hw
  rw [← hK y hne,mul_smul_comm,mul_smul_comm,← mul_assoc (coordinate _ _ _) (coordinate _ _ _),
    hD,smul_mul_assoc,one_mul] at hx
  simpa only [inv_smul_smul₀ hne] using congrArg (fun A : Mat => y⁻¹ • A) hx

def upperL (t z : ℂ) : Mat := !![0,-t*z;1,z]
def lowerL (t z : ℂ) : Mat := !![0,-t;z,1]

theorem upper_regular (hW : EndGerm 1 (q0 t)ᵀ W) (ht : t ≠ 0)
    (hx : X.det ≠ 0) : RegularCap 1 W (fun y => L t y * X) := by
  have h : CapFrame 1 W (upperL t) := by
    refine hW.capFrame ?_ ?_ ht ?_
    · apply AnalyticAt.pi (f := fun j z => upperL t z j)
      intro j
      apply AnalyticAt.pi (f := fun l z => upperL t z j l)
      intro l
      fin_cases j <;> fin_cases l <;> simp [upperL] <;> fun_prop
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [upperL,q0,Matrix.mul_apply,Fin.sum_univ_two]
    · simp [upperL,det_fin_two,mul_comm]
  apply (h.basis hx).regular
  intro y hy
  rw [← smul_mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [upperL,L,hy,sq]
  ring

theorem lower_regular (hV : EndGerm 0 (p0 t)ᵀ V) (ht : t ≠ 0)
    (hx : X.det ≠ 0) : RegularCap 0 V (fun y => L t y⁻¹ * X) := by
  have h : CapFrame 0 V (lowerL t) := by
    refine hV.capFrame ?_ ?_ ht ?_
    · apply AnalyticAt.pi (f := fun j z => lowerL t z j)
      intro j
      apply AnalyticAt.pi (f := fun l z => lowerL t z j l)
      intro l
      fin_cases j <;> fin_cases l <;> simp [lowerL] <;> fun_prop
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerL,p0,Matrix.mul_apply,Fin.sum_univ_two]
    · simp [lowerL,det_fin_two,mul_comm]
  apply (h.basis hx).regular
  intro y hy
  rw [← smul_mul_assoc]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lowerL,L,hy,sq]
  field_simp

namespace Standard
variable (p : Standard F W e s t X)
include p

theorem unit_ne : s ≠ 0 := norm_ne_zero_iff.mp (p.unit.trans_ne one_ne_zero)

theorem conjugate : conj t = -t := by
  apply Complex.ext <;> simp [p.imaginary]

theorem parameter : surface (s*t,e) := by
  by_cases ht : t = 0
  · simp [surface,ht]
  rw [surface_iff_ordinate (mul_ne_zero p.unit_ne ht)]
  exact Complex.ofReal_injective (((surface_iff p.unit_ne ht).mp p.relation).trans
    (ordinate_eq_energy p.unit p.conjugate).symm)

theorem transition (ht : t ≠ 0) :
    let H := half h 1
    let q := change H (s*t,e)
    surface q ∧ q.1 = nextS H s * nextT t ∧ (q.2 : ℂ) = nextE H s t ∧
      change H q = (s*t,e) ∧ AnalyticAt ℝ (change H) (s*t,e) := by
  have h₀ := half_ne h 1
  have hb := mul_ne_zero p.unit_ne ht
  have hH : ‖half h 1‖ = 1 := by
    rw [half,Complex.norm_exp]
    simp
  exact ⟨change_surface h₀ (p := (s*t,e)) hb,(next_parameter _ _ _).symm,
    next_ordinate hH p.unit p.conjugate,change_involutive h₀ hb p.parameter,
    analytic_change h₀ (p := (s*t,e)) hb⟩

theorem overlap_criterion :
    (∃ A : ℂ → Mat, (∀ j, ChartSection (fun w => W w * X) (fun w => lower W w * X)
          (fun τ => (A τ).col j)) ∧ ∀ τ, τ ≠ 0 → (A τ).det ≠ 0) ↔ s*t ≠ 0 := by
  rw [chart_overlap_iff p.top p.bottom,mul_ne_zero_iff]
  exact ⟨fun ht => ⟨p.unit_ne,ht⟩,And.right⟩

theorem caps (ht : t ≠ 0) :
    let H := half h 1
    RegularCap 1 (fun w => W w * X) (D H s t) ∧
    RegularCap 0 (fun w => lower W w * X) (fun y => D H s t y⁻¹) := by
  have hx : (J (half h 1) s t).det ≠ 0 := by
    rw [det_J]
    exact div_ne_zero (neg_ne_zero.mpr p.unit_ne) (pow_ne_zero 2 (half_ne h 1))
  exact ⟨upper_regular p.top ht hx,lower_regular p.bottom ht hx⟩

theorem complementary (hh : h ≠ 0) (ht : t ≠ 0) :
    let H := half h 1
    let B := switch h s t (inBasis F W X)
    Differentiable ℂ B ∧ (∀ z, (B z).det = X.det * (t * (-s/H^2))) ∧
    (∀ z, (B z).det ≠ 0) ∧ (∀ z, B (z+h) = -M z * B z) ∧
    ∀ z, B (z+1) = B z *
      (transfer (nextE H s t) (nextS H s) (nextT t) (project h z/H))ᵀ := by
  refine ⟨switch_entire _ _ _ p.entire,fun z => ?_,fun z =>
    switch_det p.unit_ne ht ((p.det z).trans_ne p.inv),fun z => switch_input hh (p.input z),
    fun z => switch_output p.unit_ne ht p.relation (p.output z)⟩
  rw [switch,det_mul,p.det,det_D _ _ _ (half_ne _ _)]

end Standard

/-- The very same sealed cylinder yields either an ordinary chart
with its full overlap criterion, or a regular complementary frame
whose output is already Harper. -/
theorem covered {s₀ : ℂ} (hs : ‖s₀‖ = 1) (he : RealUpper.Surface e s₀ k)
    (hh : 0 < h) (C : Construction h e s₀ k) :
    (∃ W E s t X, Standard C.D.F W E s t X) ∨
    ∃ u E d, C.N.translation.AntiFramed (half h 1) u E d ∧
      AntiSolution h (RealUpper.realTransfer e s₀ k) (C.N.liftAnti u) E d := by
  rcases C.N.alternative (half_sq h 1) with hf|⟨u,E,d,hp⟩
  · obtain ⟨W,p⟩ := SmoothCylinder.Frame.ordinary_exists hf
    exact .inl ⟨W,ordinary_standard hs he hh C.N hf p⟩
  exact .inr ⟨u,E,d,hp,C.N.anti_solution hp⟩

end CriticalAMO.ChartTransition
