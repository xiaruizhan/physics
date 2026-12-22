import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension

/- Do not import any project module. Elaborate the question using only
   standard instances and notation. The already-built statement is read
   as data, without installing its imports, instances or syntax. -/

open Set MeasureTheory
open scoped ENNReal

def independentQuestion : Prop :=
  ∃ d : ℝ≥0∞, d ≤ 1 ∧
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ t : ℝ,
      ∃ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
        (∀ v j, T v j = v (j + 1) + v (j - 1) +
          ((2 * Real.cos (2 * Real.pi * (j * x + t)) : ℝ) : ℂ) * v j) ∧
        dimH (spectrum ℂ T) = d

open Lean in
run_cmd do
  let env ← getEnv
  let some (.defnInfo q) := env.find? `independentQuestion
    | throwError "Independent question is missing"
  let (data, _) ← readModuleData (← findOLean `AA_Statement)
  let some stated := data.constants.find? (·.name == `critical_almostMathieu_dimension)
    | throwError "The public statement is missing"
  -- Lean extracts nested proofs in a definition body (e.g. the instance
  -- proof for the numeral 2) but leaves them inline in a theorem type.
  let expanded := q.value.replace fun e => do
    let .const name [] := e | none
    guard ((`independentQuestion).isPrefixOf name)
    let some (.thmInfo aux) := env.find? name | none
    some aux.value
  -- Reject syntactic changes first. Otherwise the kernel can spend a long
  -- time unfolding operations on ℝ while comparing two different operators.
  unless stated.levelParams.isEmpty && stated.type == expanded do
    throwError "Structural difference after expanding local proof terms"
  unless Kernel.isDefEqGuarded env {} stated.type q.value do
    throwError "The theorem is not definitionally equal to the independent question"
  logInfo "Exact match with the independently elaborated Mathlib-only question."
