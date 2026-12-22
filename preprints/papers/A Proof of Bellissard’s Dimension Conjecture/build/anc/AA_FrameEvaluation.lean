module

public import AA_CylinderDescent

/-! # Evaluation and real normalization in the ordinary chart

At one point the value of a global section is arbitrary. The wedge
pairing with a frame makes it unique, so conjugation can be checked
in just one fibre.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Frame
open Matrix Filter FrameSection Problem
open FrameWronskian (reflect)
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

variable {A : Atlas} {u v w : ℂ → Vec}

structure Whole (A : Atlas) (u : ℂ → Vec) : Prop where
  regular : Regular A u
  finite : ∃ c, EndValue u c

theorem Whole.combine (hu : Whole A u) (hv : Whole A v) (a b : ℂ) :
    Whole A (fun z => a • u z + b • v z) := by
  constructor
  · intro z
    simp only [Matrix.mulVec_add,Matrix.mulVec_smul]
    exact ((hu.regular z).const_smul (c := a)).add ((hv.regular z).const_smul (c := b))
  obtain ⟨c,g,hg,-,hg'⟩ := hu.finite
  obtain ⟨d,f,hf,-,hf'⟩ := hv.finite
  refine ⟨_,fun z => a • g z + b • f z,
    (hg.const_smul (c := a)).add (hf.const_smul (c := b)),rfl,?_⟩
  filter_upwards [hg',hf'] with z h₁ h₂
  rw [h₁,h₂]

theorem Whole.pair (ha : VolumeFrame A) (hu : Whole A u) (hv : Whole A v) (x y : ℂ) :
    wedge (u x) (v x) = wedge (u y) (v y) := by
  obtain ⟨c,hc⟩ := hu.finite
  obtain ⟨d,hd⟩ := hv.finite
  rw [wedge_eq ha hu.regular hv.regular hc hd x,wedge_eq ha hu.regular hv.regular hc hd y]

private theorem expand (x y z : Vec) (he : wedge x y = 1) :
    wedge z y • x + wedge x z • y = z := by
  unfold wedge at he ⊢
  funext i
  fin_cases i <;> simp
  · linear_combination z 0 * he
  · linear_combination z 1 * he

theorem Framed.exists_value (hf : Framed A) (a : ℂ) (x : Vec) :
    ∃ u, Whole A u ∧ u a = x := by
  obtain ⟨v,w,hv,hw,hvi,hwi,hd⟩ := hf
  have hv' : Whole A v := ⟨hv,_,hvi⟩
  have hw' : Whole A w := ⟨hw,_,hwi⟩
  exact ⟨_,hv'.combine hw' (wedge x (w a)) (wedge (v a) x),expand _ _ _ (hd a)⟩

theorem Framed.unique (hf : Framed A) (ha : VolumeFrame A) (hu : Whole A u)
    (hv : Whole A v) {a : ℂ} (he : u a = v a) : u = v := by
  obtain ⟨p,q,hp,hq,hpi,hqi,hd⟩ := hf
  have hp' : Whole A p := ⟨hp,_,hpi⟩
  have hq' : Whole A q := ⟨hq,_,hqi⟩
  funext z
  calc
    u z = _ := (expand (p z) (q z) _ (hd z)).symm
    _ = v z := by
      rw [hu.pair ha hq' z a,hp'.pair ha hu z a,he,← hv.pair ha hq' z a,
        ← hp'.pair ha hv z a,expand _ _ _ (hd z)]

theorem Whole.order_zero (ha : VolumeFrame A) (hu : Whole A u) (hv : Whole A v)
    (hne : wedge (u 0) (v 0) ≠ 0) : OrderAtInfinity u 0 := by
  obtain ⟨c,hc⟩ := hu.finite
  obtain ⟨d,hd⟩ := hv.finite
  rw [wedge_eq ha hu.regular hv.regular hc hd] at hne
  obtain ⟨g,hg,hg₀,he⟩ := hc
  refine ⟨g,hg,?_,by simpa using he⟩
  rw [hg₀]
  intro h
  simp [h,wedge] at hne

theorem Framed.fixed (hf : Framed A) (ha : VolumeFrame A) (R : Reality A)
    (hu : Whole A u) (hv : Whole A v) (hne : wedge (u 0) (v 0) ≠ 0)
    (he : R.J 1 (u 1) = u 1) (z : ℂ) (hz : z ≠ 0) :
    R.J z (u (reflect z)) = u z := by
  have hn : u 0 ≠ 0 := by intro h; simp [wedge,h] at hne
  obtain ⟨f,hf',hex⟩ := R.extend hu.regular (hu.order_zero ha hv hne)
  obtain ⟨g,hg,-,hg'⟩ := R.order hu.regular hn hex
  have hwhole : Whole A f := ⟨hf',g 0,g,hg,rfl,by simpa using hg'⟩
  have h₁ : f 1 = u 1 := by simpa [Reality.twist,reflect,he] using hex 1 one_ne_zero
  have eq := hf.unique ha hwhole hu h₁
  simpa [Reality.twist,eq] using (hex z hz).symm

end CriticalAMO.Frame
