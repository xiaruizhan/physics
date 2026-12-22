module

public import AA_W4Loop
public import AA_WindingLattice
public import AA_ChartTransitionOrdinary
public import AA_OrdinaryRigidityCap

/-! # Canonical orientation from three real ordinary samples (W5)

The matrix in the right multiplier acts by its transpose on the next
input.  The selected real constant change on the right has negative
determinant.  We never take a square root of k² to choose its sign.
-/

@[expose] public section
noncomputable section
namespace CriticalAMO.Orientation
open Matrix RealWinding
open Monodromy (Point Construction)
open Tangent (Mat)
open Complex (I)
open scoped Topology Real ComplexConjugate Matrix.Norms.Elementwise

abbrev Samples := Mat × Mat × Mat
abbrev Params := ℝ × ℂ × ℝ

def params (q : Point) : Params := (q.e,q.s,q.k)

def normFrame {h e k : ℝ} {s : ℂ} (c : Construction h e s k)
    (W : ℂ → Mat) (z : ℂ) := c.D.F.lift W z * (c.D.F.lift W 0)⁻¹

def right (A : ℂ → Mat) (z : ℂ) : Mat := ((A z)⁻¹ * A (z+1))ᵀ

def samples (h : ℝ) (A : ℂ → Mat) : Samples :=
  (right A 0,right A ((h:ℂ)/2),right A ((h:ℂ)/4))

def X (b : Samples) : Mat := b.1 - b.2.1
def C (b : Samples) : Mat := b.1 + b.2.1
def Y (b : Samples) : Mat := b.2.2 + b.2.2 - C b
def bracket (A B : Mat) : Mat := A*B-B*A

def K (b : Samples) : ℝ := -(bracket (X b) (Y b) 0 1).re
def S (b : Samples) : ℝ := (bracket (X b) (bracket (X b) (C b)) 0 1).re
def E (b : Samples) : ℝ := b.2.2.trace.re
def kSq (b : Samples) : ℝ := -(Y b).det.re / 4
def D (b : Samples) : ℝ := kSq b + 16*(1+kSq b)^2 - 4*(E b)^2*kSq b
def factor (b : Samples) : ℝ := -Real.sqrt (D b / ((K b)^2 + (S b)^2))
def read (b : Samples) : Params :=
  let k := factor b * K b
  let u := factor b * S b / (4*(1+kSq b))
  let v := -(k * E b) / (2*(1+kSq b))
  (E b,(u:ℂ)+v*I,k)

structure Aligned (b : Samples) (q : Point) (U : Mat) : Prop where
  real : IsReal U
  det : U.det.re < 0
  at0 : b.1 * U = U * Chart.matrix q 0
  atHalf : b.2.1 * U = U * Chart.matrix q (1/2)
  atQuarter : b.2.2 * U = U * Chart.matrix q (1/4)

/-- Names both the raw chart parameter and the orientation used for
the negative frame convention. The later signed representative may
change s and k simultaneously but cannot change s·ik or energy. -/
structure Oriented (h : ℝ) (A : ℂ → Mat) (p q : Point) (s t : ℂ) (E : ℝ) : Prop where
  energy : q.e = E
  parameter : q.s * (I*q.k) = s*t
  readout : read (samples h A) = params q
  smooth : ContDiffAt ℝ 1 read (samples h A)
  negative : ∃ B : ℝ → Mat, Winding.Frame h 0 (Chart.loop p) (Chart.loop q) B ∧ (B 0).det.re < 0

end CriticalAMO.Orientation
