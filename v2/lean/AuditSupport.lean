import Lean

/-!
Check every declaration in the project modules imported by Paper.
This includes generated lemmas and definitions outside the main namespace.
-/

open Lean

namespace ProofAudit

def project (n : Name) : Bool :=
  n.getRoot == `EvenPowerDigits ||
    #[`x_lemmas, `x_v4, `AppendixCore, `ExplicitCore, `SearchCore,
      `SparseCore, `TableCore, `WeightCore, `Paper].contains n

def standard (n : Name) : Bool :=
  n == `propext || n == `Quot.sound || n == `Classical.choice

def check (root : Name) : CoreM Unit := do
  let env ← getEnv
  unless env.header.moduleNames.contains root && project root do
    throwError "expected project import {root}"
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut decls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if !project mod then continue
    modules := modules + 1
    for ci in data.constants do
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
      if ci.isAxiom then
        throwError "unexpected axiom declaration {ci.name} in {mod}"
      for ax in ← collectAxioms ci.name do
        unless standard ax do
          throwError "unexpected axiom {ax} in {ci.name} from {mod}"
  logInfo m!"{root} audit checked {modules} project modules, {decls} declarations and {thms} theorems including generated lemmas."
  logInfo m!"Standard axioms allowed are propext, Classical.choice and Quot.sound."
  logInfo m!"0 compiled decisions allowed. 0 theorems use a compiled decision."

end ProofAudit
