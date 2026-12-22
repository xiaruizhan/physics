module

public import AA_W10Band
public import AA_WindingReflect

/-! # Creating the winding scheme from physical labels and chart heights

There is no assumed W10 gap or W11 decay here.  The same band width
chosen by the proved A7 is used for both parts.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set LabelLattice Gauss Filter

structure ChartData (ω : ℝ) where
  F : ℕ → P → P
  L : ℕ → P → ℝ
  C : ℝ
  chain : Chain F L (ratios ω) (digitPath ω) C
  labels : ∀ n, PhysicalLabel (L n) (ratios ω n)
  heights : ∀ n, HeightLift (ratios ω n) (F n)
  charts : ∀ n j, SignedChart F n j (ratios ω (n+1)) ω

theorem ChartData.scheme {ω : ℝ} (P : ChartData ω)
    (hs : ∀ n, Gauss.SmallDivisor (ratios ω n)) : Nonempty (Scheme ω) := by
  obtain ⟨d,hd,hA⟩ := actual_estimate
  obtain ⟨c,hc,H,hH,h₁⟩ := w10_of_label hd (P.chain 0).nonneg
  refine ⟨P.F,P.L,P.C,d,c,hd,hc,P.chain,P.charts,
    ⟨H,hH,fun n hn => h₁ (P.chain n).range.1 hn (P.labels n)⟩,?_⟩
  intro ε he
  obtain ⟨R,hR,h₂⟩ := w11_of_edge hd hA he
  exact ⟨R,hR,fun n hn => h₂ (P.chain n) hn (hs n) (P.heights n)⟩

theorem w12_of_charts (hs : ∀ᵐ ω ∂frequencies, Nonempty (ChartData ω)) : Distortion.W12 := by
  apply w12_of_scheme
  filter_upwards [hs,Monodromy.ae_good_tails] with ω hω ht
  obtain ⟨P⟩ := hω
  exact P.scheme (fun n => (ht n).2)

end CriticalAMO.Winding
