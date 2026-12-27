import CountingV3
import AuditSupport

/-! Audit all imported v3 declarations and the v2 modules they use. -/
open Lean

set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  unless env.header.moduleNames.contains `CountingV3 do
    throwError "expected CountingV3"
  let mut modules : Nat := 0
  let mut reused : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `CountingV3 then
      modules := modules + 1
    else if ProofAudit.project mod then
      reused := reused + 1
    else continue
    for ci in data.constants do
      decls := decls + 1
      if ci.isTheorem then thms := thms + 1
      if ci.isAxiom then throwError "unexpected axiom in {mod}, {ci.name}"
      for ax in ← collectAxioms ci.name do
        unless ProofAudit.standard ax do
          throwError "unexpected axiom {ax} in {mod}, {ci.name}"
  logInfo m!"Checked {modules} v3 modules and {reused} v2 modules."
  logInfo m!"Checked {decls} declarations including {thms} theorems and generated lemmas."
  logInfo m!"Only propext, Classical.choice and Quot.sound are allowed."

#print CountingV3.DensityBound
#print CountingV3.progression
#check CountingV3.Paper.most_steps_fixed_K
#check CountingV3.Paper.most_steps_even
#print axioms CountingV3.Paper.most_steps_fixed_K
#print axioms CountingV3.Paper.most_steps_even
#print CountingV3.SlopeEstimates
#print CountingV3.Initial
#print CountingV3.Moment
#print CountingV3.AffineMoments
#check CountingV3.level_estimate
#check CountingV3.block_estimate
#check CountingV3.balanced
#check CountingV3.affine_two
#check CountingV3.tail_lt
#check CountingV3.uniform_sum
#print axioms CountingV3.affine_two
#print axioms CountingV3.uniform_sum
#print CountingV3.TransformBound
#print CountingV3.MostSteps
#check CountingV3.Paper.counting
#check CountingV3.Paper.most_steps
#print axioms CountingV3.transfer
#print axioms CountingV3.Paper.counting
#print axioms CountingV3.Paper.most_steps
