module

public import AA_WindingOutput
public import AA_WindingScheme

/-! # The winding reduction in terms of individual plane maps only -/

@[expose] public section
noncomputable section
namespace CriticalAMO.Winding
open Set Filter LabelLattice Gauss

structure GeometricData (ω : ℝ) where
  F : ℕ → P → P
  L : ℕ → P → ℝ
  C : ℝ
  chain : Chain F L (ratios ω) (digitPath ω) C
  labels : ∀ n, PhysicalLabel (L n) (ratios ω n)
  heights : ∀ n, HeightLift (ratios ω n) (F n)
  graphs : ∀ n, GraphLift (ratios ω n) (ratios ω (n+1)) (F n)
  regular : ∀ n, RegularLift (ratios ω n) (ratios ω (n+1)) (F n)

def GeometricData.charts {ω : ℝ} (P : GeometricData ω) (hi : Irrational ω) : ChartData ω :=
  ⟨P.F,P.L,P.C,P.chain,P.labels,P.heights,P.chain.regularChart P.graphs P.regular hi⟩

theorem w12_of_geometry (hs : ∀ᵐ ω ∂frequencies, Nonempty (GeometricData ω)) : Distortion.W12 := by
  apply w12_of_charts
  filter_upwards [hs,ae_irrational_frequency] with ω hω hi
  exact hω.map (fun P => P.charts hi)


end CriticalAMO.Winding
