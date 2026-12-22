module

public import AA_WindingWindow
public import AA_CenterTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Reparametrizing the winding passage by the initial Harper energy -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Real LabelLattice Monodromy Chambers Distortion Gauss Filter

def sourceEnergy (t : ℝ) := energy (t,0)
def parameter (E : ℝ) := 1/2 - arctan E/π

variable {t E : ℝ}

theorem source_range (ht : t ∈ Ioo (0:ℝ) 1) :
    angle (t,0) ∈ Ioo (-(π/2)) (π/2) := by
  simp only [angle,cap,mul_zero,sin_zero,abs_zero,zero_div,arctan_zero,sub_zero]
  constructor <;> linarith [mul_pos ht.1 pi_pos,
    mul_lt_mul_of_pos_right ht.2 pi_pos]

theorem parameter_source (ht : t ∈ Ioo (0:ℝ) 1) : parameter (sourceEnergy t) = t := by
  rw [parameter,sourceEnergy,energy,arctan_tan (source_range ht).1 (source_range ht).2]
  simp only [angle,cap,mul_zero,sin_zero,abs_zero,zero_div,arctan_zero,sub_zero]
  field_simp
  ring

theorem source_continuous : ContinuousOn sourceEnergy (Ioo (0:ℝ) 1) :=
  continuousOn_tan_Ioo.comp
    (continuous_angle.comp (continuous_id.prodMk continuous_const)).continuousOn
    (fun _ ht => source_range ht)

def outputEnergy (F : ℕ → P → P) (n : ℕ) (j : Z) (E : ℝ) :=
  energy (output F n j (parameter E))

def outputCoupling (F : ℕ → P → P) (n : ℕ) (j : Z) (E : ℝ) :=
  coupling (output F n j (parameter E)).2

def domain (F : ℕ → P → P) (n : ℕ) (j : Z) :=
  {E : ℝ | output F n j (parameter E) ∈ window (1/100)}

/-- The remaining analytic and spectral assumptions on a fixed signed
chart in the output. Only reverse spectral membership is needed. -/
structure SignedChart (F : ℕ → P → P) (n : ℕ) (j : Z) (α ω : ℝ) : Prop where
  localE : LocallyLipschitzOn (domain F n j) (outputEnergy F n j)
  localK : LocallyLipschitzOn (domain F n j) (outputCoupling F n j)
  reflect : ∀ E ∈ domain F n j, Spectrum α
    (chartMatrix (outputEnergy F n j E) (outputCoupling F n j E)) → E ∈ energies ω

variable {F : ℕ → P → P} {n : ℕ} {j : Z} {ε δ b u α ω : ℝ}

theorem Passage.cross (H : Passage F n ε b u j) (he : ε ≤ 1/100) (hd : 4*ε ≤ δ)
    (h : SignedChart F n j α ω) : ∃ P : Crossing δ, P.reflects α ω := by
  let J := sourceEnergy '' Icc b u
  have hc := source_continuous.mono H.interior
  have hJ : IsCompact J := isCompact_Icc.image_of_continuousOn hc
  have hm : J ⊆ domain F n j := by
    rintro _ ⟨t,ht,rfl⟩
    change output F n j (parameter (sourceEnergy t)) ∈ window (1/100)
    rw [parameter_source (H.interior ht)]
    exact ⟨(H.maps ht).1,(H.maps ht).2.trans he⟩
  obtain ⟨A,hA⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hJ (h.localE.mono hm)
  obtain ⟨B,hB⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hJ (h.localK.mono hm)
  have hb := left_mem_Icc.mpr H.ordered.le
  have hu := right_mem_Icc.mpr H.ordered.le
  refine ⟨⟨J,hJ,isPreconnected_Icc.image _ hc,outputEnergy F n j,outputCoupling F n j,
    A,B,hA,hB,⟨sourceEnergy u,mem_image_of_mem _ hu,?_⟩,
    ⟨sourceEnergy b,mem_image_of_mem _ hb,?_⟩,?_⟩,fun E hE => h.reflect E (hm hE)⟩
  · rw [outputEnergy,parameter_source (H.interior hu)]
    exact (H.edges he).2
  · rw [outputEnergy,parameter_source (H.interior hb)]
    exact (H.edges he).1
  · rintro _ ⟨t,ht,rfl⟩
    rw [outputCoupling,parameter_source (H.interior ht)]
    exact (H.small he ht).trans hd

/-- All assumptions are on individual one-step maps or their finite
signed-chart compositions. The threshold may depend on the frequency,
but not on the prefix length. -/
structure Scheme (ω : ℝ) where
  F : ℕ → P → P
  L : ℕ → P → ℝ
  C : ℝ
  d : ℝ
  c : ℝ
  bandSize : d ∈ Ioc (0:ℝ) 1
  gap : 0 < c
  chain : Chain F L (ratios ω) (digitPath ω) C
  charts : ∀ n j, SignedChart F n j (ratios ω (n+1)) ω
  separated : ∃ H : ℝ, 0 < H ∧ ∀ n, ratios ω n < H → W10 (L n) C d c
  flat : ∀ ε : ℝ, 0 < ε → ∃ H : ℝ, 0 < H ∧ ∀ n, ratios ω n < H → W11 (F n) C d ε

theorem Scheme.passages (S : Scheme ω) (hδ : 0 < δ) :
    ∃ H : ℝ, 0 < H ∧ ∀ n, ratios ω n < H →
      ∃ P : Crossing δ, P.reflects (ratios ω (n+1)) ω := by
  let ε : ℝ := min (1/100) (δ/4)
  obtain ⟨R,hR,h₁⟩ := S.separated
  obtain ⟨T,hT,h₂⟩ := S.flat ε (by unfold ε; positivity)
  have hC := (S.chain 0).nonneg
  have hc := S.gap
  refine ⟨min (min R T) (S.c/(2*S.C+3)),by positivity,?_⟩
  intro n hn
  obtain ⟨hn',hk⟩ := lt_min_iff.mp hn
  obtain ⟨hnR,hnT⟩ := lt_min_iff.mp hn'
  have he : ε ≤ 1/100 := min_le_left _ _
  have hgap : 2*S.C+3 ≤ S.c/ratios ω n := by
    rw [le_div_iff₀ (S.chain n).range.1,mul_comm]
    exact ((lt_div_iff₀ (by positivity)).mp hk).le
  obtain ⟨b,u,j,h⟩ := S.chain.w12 S.bandSize he (h₁ n hnR) (h₂ n hnT) hgap
  exact h.cross he (by linarith [show ε ≤ δ/4 from min_le_right _ _]) (S.charts n j)

theorem w12_of_scheme (hs : ∀ᵐ ω ∂frequencies, Nonempty (Scheme ω)) : Distortion.W12 := by
  filter_upwards [hs] with ω hω
  obtain ⟨S⟩ := hω
  exact fun _ hδ => S.passages hδ

end CriticalAMO.Winding
