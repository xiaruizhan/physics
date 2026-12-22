module

public import AA_StabilityCoordinates
public import AA_GermIdentity
public import AA_OrientationSpec

/-! # Common collars for actual points of the real surface -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Stability
open Matrix Set Filter RealUpper SmoothCylinder Reflected Monodromy
open Complex (I)
open Tangent (Mat)
open scoped Topology Matrix.Norms.Elementwise ComplexConjugate

abbrev Input := EndParam.Data
abbrev Germ := Input → Family

def data (p : Point) : Input := (p.e,p.s,I*p.k)
def system (p : Point) : Family := realTransfer p.e p.s p.k

def upper (h : ℝ) (F : Germ) (p : Point) :=
  realFrame p.k (GaussianEnd.upper (F (data p)) h)
def two (U : Family) (z : ℂ) := if 0 ≤ z.im then U z else mirror U z
def ends (h : ℝ) (F : Germ) (p : Point) := two (upper h F p)

variable {p : Point} {h Y : ℝ} {F : Germ} {M U : Family}

theorem two_collar (hy : 0 < Y)
    (hr : ∀ z, (M (conj z)).map (starRingEnd ℂ) = M z)
    (ha : Upper h Y M U) : Collar h Y M (two U) := by
  have top (z : ℂ) (hz : Y ≤ |z.im|) (hp : 0 ≤ z.im) :
      AnalyticAt ℂ (two U) z ∧ (two U z).det = 1 ∧ two U (z+h) = M z * two U z := by
    rw [abs_of_nonneg hp] at hz
    obtain ⟨hd,ht,he,-⟩ := ha _ hz
    refine ⟨hd.congr ?_,by simp [two,hp,ht],by simp [two,hp,he]⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (lt_mem_nhds (hy.trans_le hz))] with w hw
    exact (ite_eq_left (le_of_lt hw)).symm
  have all (z : ℂ) (hz : Y ≤ |z.im|) :
      AnalyticAt ℂ (two U) z ∧ (two U z).det = 1 ∧ two U (z+h) = M z * two U z := by
    by_cases hp : 0 ≤ z.im
    · exact top z hz hp
    rw [abs_of_neg (not_le.mp hp)] at hz
    obtain ⟨hd,ht,he,-⟩ := ha (conj z) (by rwa [Complex.conj_im])
    refine ⟨(mirror_analytic hd).congr ?_,by simpa [two,hp] using mirror_det ht,
      by simpa [two,hp] using mirror_shift hr he⟩
    filter_upwards [Complex.continuous_im.continuousAt.eventually
      (gt_mem_nhds (not_le.mp hp))] with w hw
    exact (ite_eq_right (not_le.mpr hw)).symm
  exact ⟨fun z hz => (all _ hz).1,fun z hz => (all _ hz).2.1,fun z hz => (all _ hz).2.2⟩

def Valid (h Y : ℝ) (F : Germ) (p : Point) : Prop :=
  EndParam.Zone h F (data p) Y

theorem Valid.collar (a : Valid h Y F p) (hy : 0 < Y) :
    Collar h Y (system p) (ends h F p) :=
  two_collar hy (real p.phase_unit p.surface) (upper_adjusted a.upper)

abbrev Build (h : ℝ) (p : Point) := Construction h p.e p.s p.k

theorem Valid.agree (a : Valid h Y F p) (hh : 0 < h) (hd : Gauss.SmallDivisor h)
    (c : Build h p) :
    ∃ R : ℝ, ∀ z : ℂ, R ≤ |z.im| → c.D.F.E z = ends h F p z := by
  obtain ⟨R,hR⟩ := EndParam.normalized_above hd c.germ_spec a.norm
  obtain ⟨S,hS⟩ := AntiDecay.project_small hh c.D.pos
  refine ⟨max R S,fun z hz => ?_⟩
  obtain ⟨hr,hs⟩ := max_le_iff.mp hz
  unfold ends two upper
  split_ifs with h₀
  · rw [abs_of_nonneg h₀] at hr hs
    rw [c.D.top z (hS _ hs),realFrame,realFrame,hR _ hr]
  · rw [abs_of_neg (not_le.mp h₀)] at hr hs
    have ht := hS (conj z) (by rwa [Complex.conj_im])
    rw [norm_project_conj] at ht
    rw [c.D.bot z ht,mirror,mirror,realFrame,realFrame,hR (conj z) (by rwa [Complex.conj_im])]

end CriticalAMO.Stability
