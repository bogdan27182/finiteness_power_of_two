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
#print CountingV3.PairGrid.Classes
#print CountingV3.PairGrid.Certificate
#print CountingV3.PairGrid.Rows
#check CountingV3.PairGrid.pointwise
#print CountingV3.Slope.LiftData
#print CountingV3.Slope.Grid
#check CountingV3.Slope.max_energy
#check CountingV3.Slope.residual
#check CountingV3.Slope.ordinary_uniform
#print axioms CountingV3.Slope.ordinary_uniform
#print CountingV3.Weighted.Alphabet.Major
#print CountingV3.Weighted.Alphabet.Positive
#print CountingV3.Weighted.Alphabet.Core
#print CountingV3.Weighted.Alphabet.Scalars
#print CountingV3.Weighted.Data
#check CountingV3.Weighted.maximal_uniform
#print axioms CountingV3.Weighted.maximal_uniform
#print CountingV3.Projected.productTerm
#print CountingV3.Projected.shared
#print CountingV3.Projected.total
#print CountingV3.Projected.ThreeFactors
#check CountingV3.Projected.quadratic_of_factors
#print axioms CountingV3.Projected.quadratic_of_factors
#print CountingV3.Projected.sigma
#print CountingV3.Projected.Prefix
#print CountingV3.Projected.Profiles
#check CountingV3.Projected.factors
#print axioms CountingV3.Projected.factors
#print CountingV3.Paper.IndividualCertificates
#print CountingV3.Weighted.Alphabet
#print CountingV3.Weighted.Alphabet.Mesh
#print CountingV3.Projected.SupGrid
#print CountingV3.Weighted.Alphabet.LowCore
#check CountingV3.Weighted.Alphabet.low_growth
#print CountingV3.Projected.Cover
#check CountingV3.Projected.low_moment
#print CountingV3.Projected.Row
#print CountingV3.Projected.Expands
#check CountingV3.Projected.iterated
#print CountingV3.Projected.Splits
#print CountingV3.Projected.Assembly
#check CountingV3.Projected.terminal
#print CountingV3.Projected.Bands
#check CountingV3.Projected.row_mod
#check CountingV3.Projected.high_identity
#print CountingV3.Projected.Upper
#print CountingV3.Projected.Tables
#check CountingV3.Projected.upper_splits
#check CountingV3.Paper.counting_of_expansion
#print axioms CountingV3.Paper.counting_of_expansion
#print CountingV3.Projected.Shape.Test
#check CountingV3.Projected.Shape.regular
#check CountingV3.Projected.Shape.expanded
#print CountingV3.Projected.Law.Model
#print CountingV3.Projected.Law.Data
#check CountingV3.Projected.Law.alias_le
#check CountingV3.Projected.Law.cover
#check CountingV3.Projected.Law.tables
#print CountingV3.Projected.Sample.Approx
#print CountingV3.Projected.Sample.Digit
#print CountingV3.Projected.Sample.Low
#print CountingV3.Projected.Sample.Rows
#print CountingV3.Projected.Sample.Certificate
#check CountingV3.Projected.Sample.bound_l1
#check CountingV3.Projected.Sample.control
#check CountingV3.Projected.Sample.finite_tables
#check CountingV3.Projected.Sample.profiles_from_samples
#print axioms CountingV3.Projected.Sample.profiles_from_samples
#print CountingV3.PairGrid.Moments
#print CountingV3.PairGrid.MomentB
#check CountingV3.Correlations.affine
#check CountingV3.Correlations.long_block
#print CountingV3.Completion.Bounds
#print CountingV3.Completion.Raw
#print CountingV3.Completion.Ordinary
#print CountingV3.Completion.Maximal
#print CountingV3.Completion.Quadratic
#check CountingV3.Completion.complete
#check CountingV3.Completion.slope_estimates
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
#print CountingV3.Disc.Certificate
#print CountingV3.Disc.Grid
#print CountingV3.Disc.FirstGrid
#print CountingV3.Disc.Endpoint
#print CountingV3.Disc.SecondGrid
#print CountingV3.TransformBound
#check CountingV3.Disc.of_certificate
#print axioms CountingV3.Disc.of_certificate
#print CountingV3.MostSteps
#print CountingV3.PerPattern
#check CountingV3.Paper.individual_steps
#check CountingV3.Paper.individual_steps_even
#print axioms CountingV3.Paper.individual_steps_even
#check CountingV3.Paper.individual_patterns
#check CountingV3.Paper.distinct_patterns
#check CountingV3.Paper.most_steps_sharp
#print axioms CountingV3.Paper.most_steps_sharp
#check CountingV3.Paper.counting
#check CountingV3.Paper.counting_even
#print axioms CountingV3.Paper.counting_even
#print axioms CountingV3.Paper.distinct_patterns
#check CountingV3.Paper.most_steps
#print axioms CountingV3.transfer
#print axioms CountingV3.Paper.counting
#print axioms CountingV3.Paper.most_steps
