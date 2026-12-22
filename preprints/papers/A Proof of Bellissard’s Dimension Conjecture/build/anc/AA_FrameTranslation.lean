module

public import AA_FrameDichotomy
public import AA_FrameReflection

/-! # Translating a normalized section (Frame §3)

The translation matrix is expressed in the smooth frame on ℂ*.  Its
local changes, determinant, upper-end multipliers and compatibility with
the real structure give the hypotheses of the Wronskian theorem. These
hypotheses need not be supplied separately for any section.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.FrameSection
open Filter Matrix
open Tangent (Mat)
open FrameWronskian (reflect reflect_ne Charted Upper Reflected)
open scoped Topology ComplexConjugate

variable {A : Atlas} {R : Reality A} {ρ : ℂ} {u v : ℂ → Vec} {n : ℕ}

def unitVolume (ha : Frame.VolumeFrame A) : Volume A :=
  ⟨fun _ => 1, ha, Eventually.of_forall fun _ => rfl⟩

/-- Input on the punctured T plane.  L(z) sends the fibre at ρz to the
fibre at z. At zero use the actual diagonal twist, in its given order. -/
structure Translation (R : Reality A) (ρ : ℂ) where
  L : ℂ → Mat
  rotation : ‖ρ‖ = 1
  det : ∀ z, z ≠ 0 → (L z).det = 1
  local_change : ∀ z, z ≠ 0 → ∃ H, MatrixGerm H z ∧
    ∀ᶠ w in 𝓝 z, ∀ x, A.B z w *ᵥ (L w *ᵥ x) =
      H w *ᵥ (A.B (ρ*z) (ρ*w) *ᵥ x)
  top : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ x, A.B 0 w *ᵥ (L w *ᵥ x) =
    !![-w,0;0,-1/w] *ᵥ (A.B 0 (ρ*w) *ᵥ x)
  commute : ∀ z, z ≠ 0 → ∀ x,
    R.J z (L (reflect z) *ᵥ x) = L z *ᵥ R.J (ρ*z) x
  real_volume : ∀ z, z ≠ 0 → ∀ x y,
    ‖wedge (R.J z x) (R.J z y)‖ = ‖wedge x y‖

private theorem transformed_ne {M : Mat} {x : Vec} (hM : M.det ≠ 0) (hx : x ≠ 0) :
    M *ᵥ x ≠ 0 := fun h =>
  hx (mulVec_injective_of_det_ne_zero hM (h.trans (mulVec_zero _).symm))

private theorem components {x : Vec} (hx : x ≠ 0) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! h
  exact hx (by ext i; fin_cases i <;> simp [h])

private theorem first_coord {x : Vec} (hx : x ≠ 0) :
    ∃ M : Mat, M.det = 1 ∧ (M *ᵥ x) 0 ≠ 0 := by
  rcases components hx with h|h
  · exact ⟨1, det_one, by simpa⟩
  · exact ⟨!![0,1;-1,0], by simp [det_fin_two], by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h]⟩

private theorem charted (ha : Frame.VolumeFrame A)
    (hu : Regular A u) (hun : ∀ z, u z ≠ 0)
    (hv : ∀ z, z ≠ 0 → AnalyticAt ℂ (fun w => A.B z w *ᵥ v w) z)
    (hvn : ∀ z, z ≠ 0 → v z ≠ 0) :
    Charted (fun z c => c • u z = v z) (fun z => wedge (u z) (v z)) := by
  intro z hz
  have hb := (A.invert z).self_of_nhds
  obtain ⟨M, hM, hx⟩ := first_coord (transformed_ne hb (hun z))
  let f := fun w => M *ᵥ (A.B z w *ᵥ u w)
  let g := fun w => M *ᵥ (A.B z w *ᵥ v w)
  have H : MatrixGerm (fun _ => M) z := fun _ _ => analyticAt_const
  have hf := differentiableAt_pi.mp (H.mulVec (hu z)).differentiableAt
  have hg := differentiableAt_pi.mp (H.mulVec (hv z hz)).differentiableAt
  have hm := hM.trans_ne one_ne_zero
  have hgn : g z ≠ 0 := transformed_ne hm (transformed_ne hb (hvn z hz))
  refine ⟨fun w => f w 0, fun w => f w 1, fun w => g w 0, fun w => g w 1,
    hf 0,hf 1,hg 0,hg 1,hx,components hgn,?_⟩
  filter_upwards [ha z] with w hw
  constructor
  · change wedge (u w) (v w) = wedge (f w) (g w)
    simp only [f, g, wedge_mul, hw, hM, one_mul]
  · intro c
    have he : c • u w = v w ↔ c • f w = g w := by
      rw [← (mulVec_injective_of_det_ne_zero (hw.trans_ne one_ne_zero)).eq_iff,
        ← (mulVec_injective_of_det_ne_zero hm).eq_iff, mulVec_smul, mulVec_smul]
    rw [he]
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨h₀,h₁⟩
      ext i
      fin_cases i
      · exact h₀
      · exact h₁

namespace Translation
variable (S : Translation R ρ)

def shifted (S : Translation R ρ) (u : ℂ → Vec) (z : ℂ) : Vec :=
  S.L z *ᵥ u (ρ*z)

def W (S : Translation R ρ) (u : ℂ → Vec) (z : ℂ) : ℂ :=
  wedge (u z) (S.shifted u z)

theorem shifted_hol (hu : Regular A u) (z : ℂ) (hz : z ≠ 0) :
    AnalyticAt ℂ (fun w => A.B z w *ᵥ S.shifted u w) z := by
  obtain ⟨H,hH,he⟩ := S.local_change z hz
  have hρ : AnalyticAt ℂ (fun w : ℂ => ρ*w) z := by fun_prop
  apply (hH.mulVec ((hu (ρ*z)).comp_of_eq hρ rfl)).congr
  filter_upwards [he] with w hw
  exact (hw _).symm

theorem chart (ha : Frame.VolumeFrame A) (hu : Regular A u) (hun : ∀ z, u z ≠ 0) :
    Charted (fun z c => c • u z = S.shifted u z) (S.W u) :=
  charted ha hu hun (S.shifted_hol hu) fun z hz =>
    transformed_ne ((S.det z hz).trans_ne one_ne_zero) (hun _)

def center (A : Atlas) (u : ℂ → Vec) (z : ℂ) : Vec := A.B 0 z *ᵥ u z

theorem upper (ha : Frame.VolumeFrame A) (u : ℂ → Vec) :
    Upper (fun z c => c • u z = S.shifted u z) (S.W u)
      (fun w => center A u w 0) (fun w => center A u w 1) ρ 1 := by
  filter_upwards [S.top, (ha 0).filter_mono nhdsWithin_le_nhds] with w hw hdet
  have he : A.B 0 w *ᵥ S.shifted u w =
      !![-w,0;0,-1/w] *ᵥ center A u (ρ*w) := hw _
  constructor
  · have h := wedge_mul (A.B 0 w) (u w) (S.shifted u w)
    rw [hdet, one_mul, he] at h
    rw [W, ← h]
    simp [wedge, center, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro c hc
    rw [← hc, mulVec_smul] at he
    constructor
    · simpa [center, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he 0
    · simpa [center, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun he 1

def Symmetry (R : Reality A) (u : ℂ → Vec) (n : ℕ) : Prop :=
  ∀ z, z ≠ 0 → R.J z (u (reflect z)) = z^n • u z

theorem reflect_rot (hρ : ‖ρ‖ = 1) (z : ℂ) :
    ρ * reflect z = reflect (ρ*z) := by
  have hi : (conj ρ)⁻¹ = ρ := by
    apply inv_eq_of_mul_eq_one_left
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hρ]
    simp
  simp [reflect, hi, mul_comm]

theorem shifted_real (hr : Symmetry R u n) {z : ℂ} (hz : z ≠ 0) :
    R.J z (S.shifted u (reflect z)) = (ρ*z)^n • S.shifted u z := by
  have hρ := norm_ne_zero_iff.mp (S.rotation.trans_ne one_ne_zero)
  rw [shifted, shifted, S.commute z hz, reflect_rot S.rotation,
    hr _ (mul_ne_zero hρ hz), mulVec_smul]

theorem wedge_smul (a b : ℂ) (x y : Vec) :
    wedge (a • x) (b • y) = a*b*wedge x y := by
  simp [wedge]
  ring

theorem reflected (hr : Symmetry R u n) : Reflected (S.W u) n := by
  intro z hz
  have he := S.real_volume z hz (u (reflect z)) (S.shifted u (reflect z))
  rw [hr _ hz, S.shifted_real hr hz, wedge_smul] at he
  simpa [W, norm_mul, norm_pow, S.rotation, two_mul, pow_add] using he.symm

theorem ratio_real (hun : ∀ z, u z ≠ 0) (hr : Symmetry R u n)
    (z c d : ℂ) (hz : z ≠ 0)
    (hc : c • u z = S.shifted u z)
    (hd : d • u (reflect z) = S.shifted u (reflect z)) : ‖d‖ = ‖c‖ := by
  have hh := congrArg (R.J z) hd
  rw [R.anti z hz, hr z hz, S.shifted_real hr hz, ← hc, smul_smul, smul_smul] at hh
  have he := congrArg norm (smul_left_injective ℂ (hun z) hh)
  simp only [norm_mul, norm_pow, Complex.norm_conj, S.rotation, one_mul] at he
  exact mul_right_cancel₀ (pow_ne_zero n (norm_ne_zero_iff.mpr hz))
    (he.trans (mul_comm _ _))

/-- For the actual translated section, neither holomorphicity of W nor
its nonvanishing nor a global proportionality dichotomy are assumptions. -/
theorem wronskian (ha : Frame.VolumeFrame A) (hu : Regular A u) (hun : ∀ z, u z ≠ 0)
    (hn : 1 ≤ n) (hr : Symmetry R u n) :
    n = 1 ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ≠ 0 → S.W u z = c / z := by
  have hx := differentiableAt_pi.mp (hu 0).differentiableAt
  have hn₀ : center A u 0 ≠ 0 :=
    transformed_ne (A.invert 0).self_of_nhds (hun 0)
  obtain ⟨he,hc,hw⟩ := FrameWronskian.wronskian hn (S.chart ha hu hun) (S.upper ha u)
    (hx 0) (hx 1) (components hn₀) (S.ratio_real hun hr) (S.reflected hr)
  exact ⟨he, _, hc, hw⟩

/-- The nontrivial alternative, before multiplying by the half power. -/
def SimpleSection (S : Translation R ρ) : Prop :=
  ∃ (u : ℂ → Vec) (c : ℂ), Regular A u ∧ (∀ z, u z ≠ 0) ∧ OrderAtInfinity u 1 ∧
    Symmetry R u 1 ∧ c ≠ 0 ∧ ∀ z, z ≠ 0 → S.W u z = c / z

theorem simple_of_vanishing (ha : Frame.VolumeFrame A) (h : Frame.HasVanishingSection A) :
    S.SimpleSection := by
  obtain ⟨u,n,hu,hun,hn,hui⟩ := h
  obtain ⟨d,hd,hR⟩ := R.normalize_phase (unitVolume ha) hu hun hn hui
  have hd₀ := norm_ne_zero_iff.mp (hd.trans_ne one_ne_zero)
  let v := fun z => d • u z
  have hconst (z : ℂ) : AnalyticAt ℂ (fun _ : ℂ => d) z := analyticAt_const
  have hv : Regular A v := by
    intro z
    simp only [v, mulVec_smul]
    exact (hconst z).smul (hu z)
  have hvn (z : ℂ) : v z ≠ 0 := smul_ne_zero hd₀ (hun z)
  obtain ⟨rfl,c,hc,hw⟩ := S.wronskian ha hv hvn hn hR
  refine ⟨v,c,hv,hvn,?_,hR,hc,hw⟩
  obtain ⟨g,hg,hg₀,hg'⟩ := hui
  refine ⟨fun w => d • g w, (hconst 0).smul hg, smul_ne_zero hd₀ hg₀, ?_⟩
  filter_upwards [hg'] with w hw
  simp only [v, hw, smul_comm d]

/-- The Cauchy integral dichotomy supplies either a global frame or
a real-normalized simple section with explicit nonzero Wronskian. -/
theorem dichotomy {p : Frame.Problem} (ha : Frame.VolumeFrame A) (had : p.Adapts A) :
    Frame.Framed A ∨ S.SimpleSection := by
  rcases Frame.dichotomy ha had with h|h
  · exact .inr (S.simple_of_vanishing ha h)
  · exact .inl h

end Translation
end CriticalAMO.FrameSection
