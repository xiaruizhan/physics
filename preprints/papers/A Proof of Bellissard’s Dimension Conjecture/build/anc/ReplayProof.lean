import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/- Standalone diagnostic, NOT imported by the proof. Like leanchecker --fresh
   but restricts replay to the transitive constant closure of the statements
   below. No project code is executed. No Mathlib declarations are present
   in the initial kernel environment. -/

open Lean

def targets : List Name :=
  [`critical_almostMathieu_dimension, `CriticalAMO.bellissard_all_phases,
   `CriticalAMO.bellissard, `CriticalAMO.phaseH_apply]

def collectProof (env core : Environment) : IO (Std.HashMap Name ConstantInfo) := do
  let mut out : Std.HashMap Name ConstantInfo := {}
  let mut pending := targets ++ [`Eq, `Quot, `String.ofList, `Char.ofNat]
  repeat
    let n :: ns := pending | break
    pending := ns
    if out.contains n then continue
    let some ci := env.find? n | throw (IO.userError s!"Missing: {n}")
    if ci.isUnsafe || ci.isPartial then throw (IO.userError s!"Nonlogical dependency: {n}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unapproved axiom: {n}")
      let some (.axiomInfo base) := core.find? n
        | throw (IO.userError s!"Axiom absent from Lean Init: {n}")
      unless ci.levelParams == base.levelParams && ci.type == base.type do
        throw (IO.userError s!"Nonstandard axiom signature: {n}")
      IO.println s!"Axiom matched Lean Init: {n}"
    out := out.insert n ci
    for d in ci.getUsedConstantsAsSet do pending := d :: pending
    if let .inductInfo iv := ci then pending := iv.all ++ pending
  return out

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let core ← importModules #[{ module := `Init }] {}
  let source ← importModules #[{ module := `AA_Statement }] {}
  let decls ← collectProof source core
  IO.println "Replaying the dependency closure in an empty Lean kernel environment."
  (← IO.getStdout).flush
  let fresh := (← mkEmptyEnvironment).toKernelEnv
  let checked ← fresh.replay decls
  for n in targets do
    let some (.thmInfo th) := checked.find? n | throw (IO.userError s!"Not replayed: {n}")
    unless th.type == decls[n]!.type do throw (IO.userError s!"Type mismatch: {n}")
    IO.println s!"Kernel accepted: {n}"
