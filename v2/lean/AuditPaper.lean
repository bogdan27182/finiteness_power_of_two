import Paper
import AuditSupport

/-! Inspect the actual types as well as the axiom lists. -/

set_option maxHeartbeats 0 in
run_elab ProofAudit.check `Paper

#check EvenPowerDigits.Paper.counting
#check EvenPowerDigits.Paper.two_blocks
#check EvenPowerDigits.Paper.one_block
#check EvenPowerDigits.Paper.explicit_bounds
#check EvenPowerDigits.Paper.sparse_finiteness

#print axioms EvenPowerDigits.Paper.counting
#print axioms EvenPowerDigits.Paper.two_blocks
#print axioms EvenPowerDigits.Paper.one_block
#print axioms EvenPowerDigits.Paper.explicit_bounds
#print axioms EvenPowerDigits.Paper.sparse_finiteness

/- Definitions, intermediate results and finite inputs. -/
#print EvenPowerDigits.Statements.S
#print EvenPowerDigits.Statements.w
#print EvenPowerDigits.Statements.s
#print EvenPowerDigits.Statements.b
#print EvenPowerDigits.Statements.h
#print EvenPowerDigits.Statements.N
#print EvenPowerDigits.Statements.residue
#print EvenPowerDigits.Statements.suffix
#print EvenPowerDigits.Statements.both
#print EvenPowerDigits.Statements.restrict
#print EvenPowerDigits.Statements.α
#print EvenPowerDigits.Statements.Transfer
#print EvenPowerDigits.Statements.Weighted
#print EvenPowerDigits.Statements.Normalized
#print EvenPowerDigits.Statements.Moments
#print EvenPowerDigits.Higher.Formula
#print EvenPowerDigits.Dim.System
#print EvenPowerDigits.Statements.runCount
#print EvenPowerDigits.Search.AnyWeight.Reach
#print EvenPowerDigits.Search.AnyWeight.visits
#print EvenPowerDigits.Questions.Target
#print EvenPowerDigits.Questions.exampleEnding
#print EvenPowerDigits.Search.Table.treeSet
#print EvenPowerDigits.Search.Table.AllLevels
#print EvenPowerDigits.Search.Table.branch
#print EvenPowerDigits.weightFive
#print EvenPowerDigits.Search.cap

#check EvenPowerDigits.Statements.doubling
#check EvenPowerDigits.period_ending
#check EvenPowerDigits.reduction
#check EvenPowerDigits.reduction_zero
#check EvenPowerDigits.TwoAdic.actual_end
#check EvenPowerDigits.TwoAdic.maximum_19
#check EvenPowerDigits.TwoAdic.uniform_bounds
#check EvenPowerDigits.Statements.moments
#check EvenPowerDigits.Higher.suffix_card
#check EvenPowerDigits.Higher.class_completion
#check EvenPowerDigits.Spectrum.digit_test
#check EvenPowerDigits.Statements.short
#check EvenPowerDigits.Higher.d_one
#check EvenPowerDigits.Higher.d_two
#check EvenPowerDigits.Higher.dyadic_card
#check EvenPowerDigits.Dim.System.word_dimension
#check EvenPowerDigits.Dim.Biased.biased_dimension
#check EvenPowerDigits.Noda.proposed_indicator
#check EvenPowerDigits.Dim.System.probability_rates
#check EvenPowerDigits.Dim.System.conditional_ball
#check EvenPowerDigits.Dim.neighborhood_edges
#check EvenPowerDigits.Dim.small_sumsets_power
#check EvenPowerDigits.Dim.plunnecke
#check EvenPowerDigits.Dim.fill_block
#check EvenPowerDigits.Dim.regular_tree
#check EvenPowerDigits.Dim.regular_blocks
#check EvenPowerDigits.Search.first_forbidden
#check EvenPowerDigits.Search.AnyWeight.answers_spec
#check EvenPowerDigits.Statements.sparse_finite
#check EvenPowerDigits.Statements.runs_exact
#check EvenPowerDigits.Questions.suffix_criterion
#check EvenPowerDigits.Questions.both_criterion
#check EvenPowerDigits.Questions.fourth_order
#check EvenPowerDigits.Questions.bounded_density
#check EvenPowerDigits.Questions.distinct_continuations
#check EvenPowerDigits.Questions.continuation_examples
#check EvenPowerDigits.Questions.regular_finite
#check EvenPowerDigits.Questions.unique_parameter
#check EvenPowerDigits.Questions.long_run
#check EvenPowerDigits.Search.Table.partition11
#check EvenPowerDigits.Statements.first_five
#check EvenPowerDigits.Statements.sparse_positive
#check EvenPowerDigits.Search.AnyWeight.example_branch
#check EvenPowerDigits.Search.Table.at_length

/- Axiom lists for the supporting results. -/
#print axioms EvenPowerDigits.Statements.geometry
#print axioms EvenPowerDigits.Statements.doubling
#print axioms EvenPowerDigits.Statements.example_128
#print axioms EvenPowerDigits.Statements.S_effective
#print axioms EvenPowerDigits.period_ending
#print axioms EvenPowerDigits.reduction
#print axioms EvenPowerDigits.reduction_zero
#print axioms EvenPowerDigits.mean_f
#print axioms EvenPowerDigits.period_bounds
#print axioms EvenPowerDigits.suffix_uniform
#print axioms EvenPowerDigits.TwoAdic.actual_end
#print axioms EvenPowerDigits.TwoAdic.maximum_19
#print axioms EvenPowerDigits.TwoAdic.uniform_bounds
#print axioms EvenPowerDigits.Statements.transfer
#print axioms EvenPowerDigits.Statements.moments
#print axioms EvenPowerDigits.Norms.quadratic_holder
#print axioms EvenPowerDigits.Spectrum.coefficient_mass
#print axioms EvenPowerDigits.Spectrum.digit_test
#print axioms EvenPowerDigits.Spectrum.full_rates
#print axioms EvenPowerDigits.Spectrum.short_rates
#print axioms EvenPowerDigits.Spectrum.pair_error
#print axioms EvenPowerDigits.Spectrum.group_mass
#print axioms EvenPowerDigits.Spectrum.full_relative
#print axioms EvenPowerDigits.Spectrum.short_relative
#print axioms EvenPowerDigits.Higher.class_completion
#print axioms EvenPowerDigits.Higher.dyadic_card
#print axioms EvenPowerDigits.Higher.dyadic_ratio
#print axioms EvenPowerDigits.Higher.moment_diagonal
#print axioms EvenPowerDigits.Higher.d_one
#print axioms EvenPowerDigits.Higher.d_two
#print axioms EvenPowerDigits.Higher.off_diagonal
#print axioms EvenPowerDigits.Statements.full
#print axioms EvenPowerDigits.Statements.short
#print axioms EvenPowerDigits.Dim.System.digit_dimension
#print axioms EvenPowerDigits.Dim.System.word_dimension
#print axioms EvenPowerDigits.Dim.System.probability_rates
#print axioms EvenPowerDigits.Dim.System.prefix_tail
#print axioms EvenPowerDigits.Dim.System.conditional_ball
#print axioms EvenPowerDigits.Dim.System.word_separation
#print axioms EvenPowerDigits.Dim.neighborhood
#print axioms EvenPowerDigits.Dim.neighborhood_edges
#print axioms EvenPowerDigits.Dim.small_sumsets
#print axioms EvenPowerDigits.Dim.small_sumsets_power
#print axioms EvenPowerDigits.Dim.cost_upper
#print axioms EvenPowerDigits.Dim.plunnecke
#print axioms EvenPowerDigits.Dim.fill_block
#print axioms EvenPowerDigits.Dim.regular_tree
#print axioms EvenPowerDigits.Dim.regular_blocks
#print axioms EvenPowerDigits.Dim.Paper.sigma_eq
#print axioms EvenPowerDigits.Dim.Biased.biased_dimension
#print axioms EvenPowerDigits.Noda.indicator_limsup
#print axioms EvenPowerDigits.Noda.weighted_limsup
#print axioms EvenPowerDigits.Noda.proposed_indicator
#print axioms EvenPowerDigits.Statements.sparse_finite
#print axioms EvenPowerDigits.Search.first_forbidden
#print axioms EvenPowerDigits.Search.stride
#print axioms EvenPowerDigits.Search.AnyWeight.state_bound
#print axioms EvenPowerDigits.Search.AnyWeight.visit_spec
#print axioms EvenPowerDigits.Search.AnyWeight.answers_spec
#print axioms EvenPowerDigits.Search.AnyWeight.Reach.valid
#print axioms EvenPowerDigits.Search.AnyWeight.reach_of_node
#print axioms EvenPowerDigits.Search.AnyWeight.finite_visits
#print axioms EvenPowerDigits.Search.Recipes.same_states
#print axioms EvenPowerDigits.Search.Recipes.full_search
#print axioms EvenPowerDigits.Statements.runs_exact
#print axioms EvenPowerDigits.Search.first_twelve
#print axioms EvenPowerDigits.Search.direct320
#print axioms EvenPowerDigits.Search.long_enough
#print axioms EvenPowerDigits.Search.initial_thirty
#print axioms EvenPowerDigits.Search.initial_twenty_eight
#print axioms EvenPowerDigits.Search.Terminal.two_examples
#print axioms EvenPowerDigits.Questions.suffix_criterion
#print axioms EvenPowerDigits.Questions.both_criterion
#print axioms EvenPowerDigits.Questions.averaged_moments
#print axioms EvenPowerDigits.Questions.fourth_order
#print axioms EvenPowerDigits.Questions.bounded_density
#print axioms EvenPowerDigits.Questions.distinct_continuations
#print axioms EvenPowerDigits.Questions.continuation_examples
#print axioms EvenPowerDigits.Questions.not_periodic
#print axioms EvenPowerDigits.Questions.regular_finite
#print axioms EvenPowerDigits.Questions.unique_class
#print axioms EvenPowerDigits.Questions.unique_parameter
#print axioms EvenPowerDigits.Questions.long_run
#print axioms EvenPowerDigits.Appendix.exact_minima
#print axioms EvenPowerDigits.Appendix.circle_lower
#print axioms EvenPowerDigits.Appendix.arcs_lower
#print axioms EvenPowerDigits.Appendix.logarithm_checks
#print axioms EvenPowerDigits.Appendix.normalized_exponents
#print axioms EvenPowerDigits.Appendix.strict_rates
#print axioms EvenPowerDigits.Search.Table.finite_tree
#print axioms EvenPowerDigits.Search.Table.diagonal
#print axioms EvenPowerDigits.Search.Table.Row.all_levels
#print axioms EvenPowerDigits.Search.Table.split_at
#print axioms EvenPowerDigits.Search.Table.partition11
#print axioms EvenPowerDigits.Statements.first_five
#print axioms EvenPowerDigits.Statements.sparse_positive
#print axioms EvenPowerDigits.Search.AnyWeight.example_branch
#print axioms EvenPowerDigits.Search.Table.full_word
#print axioms EvenPowerDigits.Search.Table.at_length

/- Mathematical conclusions with explicit inputs. -/
#print EvenPowerDigits.Search.Node
#print EvenPowerDigits.Search.through
#print EvenPowerDigits.Search.nodes
#print EvenPowerDigits.Appendix.Row
#print EvenPowerDigits.Appendix.Parameters.action
#print EvenPowerDigits.Appendix.Parameters.operatorRatio

#check EvenPowerDigits.Paper.through_twelve_of_check
#check EvenPowerDigits.Paper.shifted_of_empty
#check EvenPowerDigits.Paper.bounded_of_empty
#check EvenPowerDigits.Paper.empty_of_run
#check EvenPowerDigits.Appendix.transfer_table_of_checks
#check EvenPowerDigits.Appendix.Parameters.floor_action
#check EvenPowerDigits.Appendix.Parameters.ratio_eq
#check EvenPowerDigits.TwoAdic.construction
#check EvenPowerDigits.TwoAdic.weighted_estimates
#check EvenPowerDigits.TwoAdic.vector_extrema
#check EvenPowerDigits.Explicit.weighted
#check EvenPowerDigits.Explicit.no_large_digits
#check EvenPowerDigits.Explicit.few_large_digits
#check EvenPowerDigits.Explicit.imbalance_rates
#check EvenPowerDigits.Search.follow
#check EvenPowerDigits.Search.Recipes.Correct.level_eq

#print axioms EvenPowerDigits.Paper.through_twelve_of_check
#print axioms EvenPowerDigits.Paper.shifted_of_empty
#print axioms EvenPowerDigits.Paper.bounded_of_empty
#print axioms EvenPowerDigits.Paper.empty_of_run
#print axioms EvenPowerDigits.Appendix.transfer_table_of_checks
#print axioms EvenPowerDigits.Appendix.Parameters.floor_action
#print axioms EvenPowerDigits.Appendix.Parameters.ratio_eq
#print axioms EvenPowerDigits.TwoAdic.construction
#print axioms EvenPowerDigits.TwoAdic.weighted_estimates
#print axioms EvenPowerDigits.TwoAdic.vector_extrema
#print axioms EvenPowerDigits.Explicit.weighted
#print axioms EvenPowerDigits.Explicit.no_large_digits
#print axioms EvenPowerDigits.Explicit.few_large_digits
#print axioms EvenPowerDigits.Explicit.imbalance_rates
#print axioms EvenPowerDigits.Search.follow
#print axioms EvenPowerDigits.Search.Recipes.Correct.level_eq

#check EvenPowerDigits.Paper.empty_of_zero_count
#check EvenPowerDigits.Paper.list_of_empty
#check EvenPowerDigits.Paper.further_of_checks
#check EvenPowerDigits.Search.Table.histogram_spec
#print axioms EvenPowerDigits.Paper.empty_of_zero_count
#print axioms EvenPowerDigits.Paper.list_of_empty
#print axioms EvenPowerDigits.Paper.further_of_checks
#print axioms EvenPowerDigits.Search.Table.histogram_spec
