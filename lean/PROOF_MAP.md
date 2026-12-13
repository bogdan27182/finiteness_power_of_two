# Proof map for draft v8

The declaration names below omit the common prefix `EvenPowerDigits.`. The module paths and namespaces sometimes differ. For
example, modules in `Dimension` use the namespace `Dim`. The two
exponent conventions are related by `m = n − 1`. Digit positions start at
zero and increase from the units digit.

## Numbered equations

The equations are numbered consecutively across sections. The transfer
operators use `d + 1` for the positive residue depth printed as d in the
paper. Thus the Lean fourth-moment witnesses at 2 and 5, and the maximum
witness at 6, have depths 3, 6 and 7 respectively.

| Equation | Content | Lean declarations |
| --- | --- | --- |
| (1) | Carries | `carry`, `Statements.doubling` |
| (2)–(4) | Word rates and the actual suffix count | `TwoAdic.uniform_bounds`, `period_bounds`, `TwoAdic.actual_end` |
| (5)–(6) | Rates and quadratic cancellation | `gain`, `Statements.Weighted`, `Statements.moments` |
| (7)–(8) | Splitting and the fourth norm on a coset | `H_split`, `Norms.coset_fourth` |
| (9) | Positive transfer operators | `Norms.R₄`, `Norms.Rmax`, `Appendix.Parameters.branch_eq` |
| (10) | Final vector bounds | `Appendix.Parameters.step`, `Appendix.Parameters.fourthWitness`, `Appendix.Parameters.peakWitness` |
| (11) | Affine logarithmic rate | `decayLog`, `decayLog_anti`, `Appendix.normalized_exponents` |
| (12) | Trigonometric polynomial | `frequency`, `coefficient`, `digitPolynomial`, `InArcs` |
| (13)–(15) | Coefficient groups, error term and decay | `Spectrum.group_mass`, `Spectrum.pair_error`, `Spectrum.full_rates`, `Spectrum.short_rates` |
| (16) | Choice of moment order | `Dim.Paper.Dq_limit`, `Dim.Paper.choose_q` |
| (17) | Rescaled tail and convolution | `Dim.Paper.tail_moment`, `Dim.Paper.norm_convolution_ball` |
| (18) | Upper bound on repeated sums | `Dim.Paper.comparable`, `Dim.Paper.small_repeated` |
| (19) | Product of the selected branching numbers | `Dim.Paper.choose_starts`, `Dim.Paper.partition`, `Dim.Paper.full`, `Dim.Paper.path_product`, `Dim.Paper.tree_leaf` |
| (20) | Compatible periodic endings | `Search.crt` |
| (21) | Lift test modulo a power of five | `Search.tree_test` |
| (22) | Hypothesis of the conditional finiteness argument | `Questions.Target`, `Questions.suffix_criterion` |

## 1. Statements in decimal digits

`Paper` gives the main results in decimal digits. The finite inputs for
the two classifications are listed in Sections 7 and 8 below.
The cutoff in `Statements.S` is a real number. Its defining finite set is
the interval from 1 through its floor. `Statements.count_positions`
identifies the list count with the cardinality of the set of positions.
This allows implicit zeros above the leading digit in fixed-length tests.
`Statements.doubling` proves (1) and `Statements.example_128` checks the
carry and the subtraction of 50. `Statements.first_five` computes the
powers 2, 4, 8, 64 and 2048 and checks all their digits.

`Statements.residue`, `suffix`, `both` and `restrict` use the same `J`
and the same single residue as Theorem 1.2. The shift is an integer.
`Statements.suffix_eq` and `both_eq` identify these sets with the internal
tests at index `J − 1`. `Statements.geometry` checks disjointness and
the two rounding errors in the position and length of the upper block.
`Statements.two_blocks_exact_of` transfers all the bounds to these sets.

The declarations `Paper.counting`, `Paper.two_blocks`, `Paper.one_block`
and `Paper.explicit_bounds` have no computational hypotheses.

## 2. Admissible endings

| Result | Lean declarations |
| --- | --- |
| Lemma 2.1, order, occurrence and unique exponent class | `Lift.period_iff`, `period_ending` |
| Lemma 2.2, including the ceiling and the case K = 0 | `ceil_period`, `reduction_nat`, `reduction`, `reduction_zero` |
| Average size and empty word | `mean_f`, `length_zero` |
| Transfer on the 2-adic integers and positivity | `TwoAdic.F_succ`, `TwoAdic.F_pos`, `TwoAdic.F_eq` |
| Exact ratio at level 19 and uniform bounds | `imbalance_19`, `ratio_constants`, `TwoAdic.maximum_19`, `TwoAdic.uniform_bounds` |
| Complete periods, general shift and shift zero | `period_bounds`, `suffix_uniform`, `TwoAdic.actual_end` |

The `Effective` modules verify the integer recurrence and the extrema at
level 19. The uniform estimates there use the ratio of the actual maximum
and minimum. The original, smaller two-block development also gives
coarser constants that suffice for the exponent.

## 3. Quadratic sums

* `Y_card` and `Wsum` give the quotient parametrization and the quadratic
  sum. `G_transform` identifies the normalized Fourier sum with the product
  over digits. `G_split`, `H_split` and `Norms.coset_fourth` treat the
  real shift through each split.
* In the `Norm` modules, `Norms.E₄_step` and `Norms.Emax_step` bound the
  two families of suprema. The monotonicity and homogeneity proofs give
  `Norms.E₄_iterate` and `Norms.Emax_iterate`. `Statements.transfer`
  states Lemma 3.2, including the elementary bound with rate 6/5.
* `Norms.at_most_three` handles both parities of the quadratic index.
  `Norms.quadratic_holder` gives the Hölder bound,
  `Norms.sharp_of_vectors` the quadratic estimate, and
  `normalized_quadratic_of` the two normalized estimates and the further
  exponential saving for `q/w ≥ 0.014`.
  `Statements.moments` includes the weighted and normalized parts of
  Theorem 3.1.

## 4. A second block and moments

| Result | Lean declarations |
| --- | --- |
| Lemma 4.1, progression parameters and class size | `Higher.affine_exists`, `Higher.Affine.reindex`, `Higher.Affine.card`, `Higher.suffix_card` |
| Lemma 4.2, completion with integer frequency and valuation | `Higher.Affine.complete`, `Higher.Affine.completion_max`, `Higher.class_completion` |
| The coefficient bound for a segment and the logarithmic loss | `Spectrum.coefficient_bound`, `Spectrum.coefficient_mass` |
| Lemma 4.3, the circle integral, coefficient sum, and polynomial lower bounds | `Spectrum.mean`, `Spectrum.total`, `Spectrum.digit_test` |
| Frequency uniqueness, group mass and 5-adic valuation | `Spectrum.key_injective`, `Spectrum.group_mass`, `Spectrum.group_valuation` |
| Error bound, geometric sum and vanishing relative error | `Spectrum.pair_error`, `Spectrum.relative_error`, `Spectrum.full_relative`, `Spectrum.short_relative` |
| Class and counting bounds, Theorems 1.1–1.2 and Remark 4.4 | `Spectrum.saving`, `Statements.full`, `Statements.short` |
| Corollary 4.5 on complete periods and dyadic intervals | `Higher.Formula`, `Higher.higher_moments`, `Higher.dyadic_ratio`, `Higher.dyadic_card` |
| Ordered tuples, diagonal terms and the first differing index | `Higher.moment_diagonal`, `Higher.d_one`, `Higher.d_two`, `Higher.off_diagonal` |

The declarations `Statements.full_argument`, `Statements.short_argument`,
`Statements.transfer_argument` and `Statements.moment_argument` take
transfer witnesses as inputs. Separate witnesses checked in the kernel
give the unconditional results. Reconstructing the particular iterates
listed in Table 3 is unnecessary for these bounds.

## 5. Largest classes in a digit system

The data in `Dim.System` include the prime, its exponent, the coprime
factor and the allowed digits. The series takes values in the actual
p-adic integers. `Dim.System.μ` is the image of the independent digit
law. The following declarations use prefix `Dim.` unless indicated.

| Result | Lean declarations |
| --- | --- |
| Theorem 5.1 for the ball masses and word counts | `System.digit_dimension`, `System.word_dimension` |
| Biased example in base six | `Biased.biased_mass`, `Biased.biased_dimension` |
| Lemma 5.3(a), convolution and agreement on balls | `System.prefix_tail`, `System.prefix_agrees`, `System.m_multiple`, `System.conditional_convolution` |
| Lemma 5.3(b), real q greater than 1 and all depths | `System.probability_submult`, `System.probability_rates`, `System.moment_comparison` |
| Lemma 5.3(c,d) | `System.conditional_ball`, `System.word_separation` |
| Additive energy and Lemmas 5.4–5.5 | `energy_eq`, `neighborhood_edges`, `small_sumsets_power`, `cost_upper` |
| Lemmas 5.6–5.8 | `plunnecke`, `fill_block`, `regular_tree`, `regular_blocks` |
| Contradiction from two regularizations | `Paper.incompatible_rates`, `Paper.sigma_eq`, `Paper.dimension` |

`Dim.neighborhood` and `Dim.small_sumsets` are the versions used internally.
`Dim.small_sumsets_power` states the factor L^(4/r) with C₀ = 32.
The modules in `Dimension.Paper` give the two regularizations of
Section 5. A second proof via pruning appears in `Dimension.Strict`
and `Dimension.Limits`. The decimal specialization gives
`Dim.word_max_limit`. `Statements.family_exact`, `pattern_bound`,
`word_bound` and `power_bound` implement the shift bijection, the split
of the positive loss and the cutoff `⌊log₅ X⌋ + 2` in
Theorem 1.3.

`Noda.Ω_card`, `Noda.singleton_valuation` and `Noda.indicator_limsup`
prove Corollary 5.2, including small alphabets and the convention that
the logarithm of zero is negative infinity. `Noda.proposed_indicator`
uses the weighted product in the paper. `Noda.weighted_limsup` proves the
parity bound for nonnegative weights. The improvement to the mean of
the ten weights is stated for indicator functions.

## 6. Explicit one-block bounds

`Paper.explicit_bounds` proves both inequalities of Theorem 1.4.
The proof uses `Effective.endpoint_of_window` and the short fourth-moment
bound for long windows. The stronger estimate `effective_endpoint`
has exponent 1 − log₅ 2.

The proof using the vector in the paper is also formalized with its
finite comparisons explicit.

* `TwoAdic.split` and `TwoAdic.discrepancy_ratio` give the imbalance
  identity. `Explicit.imbalance_rates` deduces the estimates at all
  lengths from an imbalance check at one depth. For the numerical
  claim at depth 27 the input is `Explicit.imbalanceCheck 27 8303 42040092251 = true`.
* `TwoAdic.construction` relates the integer arrays to the simultaneous
  floor updates. `TwoAdic.vector_extrema` and `TwoAdic.weighted_estimates`
  give the extrema and transfer inequalities given `Explicit.checkVector v = true`.
  The particular vector in the paper uses depth 30 and 16 updates.
* `Explicit.weighted` gives the factor 7.83. `Explicit.no_large_digits`
  and `Explicit.few_large_digits` deduce the two bounds from the vector
  check. Neither the depth-27 nor the depth-30 computation is an input to
  `Paper.explicit_bounds`.

## 7. Sparse exponents and Table 1

* `Search.crt`, `Search.R_unique`, `Search.R_short` and
  `Search.first_forbidden` prove the representative formula,
  compatibility and Lemma 7.1. `Search.next_before` proves the strict
  bound on the next nonzero position. `Search.AnyWeight.example_branch`
  checks the failed zero choice at e = 1 and the successful lift to 5.
* `Search.cap` is the iterated numerical bound. `sparse_bound` applies it
  to m. `Statements.sparse_positive` and `Statements.sparse_finite` give
  the bound and finiteness statement for n.
  `Search.AnyWeight.state_bound` bounds all visited states.
  `Search.AnyWeight.visit` is a terminating traversal with no fixed depth
  limit. `Search.AnyWeight.answers_spec` proves its soundness and
  completeness for every finite weight budget.
* `Search.Recipes.same_states` relates the CRT, stride, decimal and
  modular-power versions of the finite traversal. `Search.stride`
  gives the sibling update. `Search.AnyWeight.Reach` describes the partial
  states and `Search.AnyWeight.finite_visits` proves their finiteness.
* `Paper.sparse_finiteness` proves the effective bound and finiteness for
  every H without a computation. `Paper.through_twelve_of_check` gives
  the classification m = 1, 2, 5, 10 from `Search.through 12 = true`.
  The proof of this implication uses `Search.sparse_of_check`, including
  the case of arbitrarily large exponents. The Table 1 totals are separate.
* `Statements.separated`, `runs_strict` and `runs_exact` prove
  Proposition 7.2 for ordinary decimal expansions over the alphabet
  {1, 2}. The run lengths are unrestricted.

## 8. Bounded exponents and Table 2

`Search.Node` specifies the least representative, cutoff and digit test.
`Search.Node.parent`, `Search.Node.lift`, `Search.follow` and
`Search.tree_test` give the pruning argument, uniqueness and the exact
test modulo a power of five. `Search.Recipes.full_search` proves the
count agreement with the traversal that maintains a residue modulo
5^81. `Search.direct320` and `Search.long_enough` cover the small
exponents and the length threshold.

The only finite input to `Paper.bounded_of_empty` is
`Search.nodes (10^21) 80 = ∅`. The paper's implementation reports zero
survivors at depth 80. The following steps explain the implication.

1. `Search.Table.histogram_spec` proves the interpretation of each
   histogram entry in the Lean algorithm. `Paper.empty_of_zero_count`
   turns a zero count into emptiness. `Paper.empty_of_run` also proves
   the implication directly from the base-five version of the traversal.
2. `Paper.shifted_of_empty` uses `Search.follow` to show that a successful
   exponent at least 320 would supply a member of the empty set. The
   smaller exponents are covered by the kernel check `Search.direct320`.
3. `Paper.bounded_of_empty` transfers this to ordinary decimal digits,
   including both upper endpoints. `Paper.list_of_empty` gives the full
   list n = 1, 2, 3, 6, 11. `Paper.further_of_checks` combines the two
   finite inputs to give the restrictions on any further solution.

`Search.Table.treeSet` defines the tree without a depth cutoff.
`Search.Table.at_length` and `Search.Table.full_word` identify the test
at and above the decimal length through the exponent.
`Search.Table.partition11` proves the decomposition into 18,056 subtrees
and 12,037 earlier nodes. `Search.initial_twenty_eight` and
`Search.initial_thirty` use the word recurrence at the initial levels.
The four full traversals, their totals and their timings are outside the
mathematical build. No claim here relies on interpreting a text log in Lean.

## 9. The remaining questions

All names in this section have prefix `Questions.`.

* `norm_Z_lower` gives the arc argument. `suffix_criterion` and
  `both_criterion` are conditional finiteness theorems. `averaged_moments`
  and `fourth_order` prove the available estimates on shorter blocks.
* `haar_ball`, `le_of_balls` and `bounded_density` prove the equivalence
  in Problem 9.1 for normalized Haar measure and the Radon–Nikodym
  derivative of the decimal digit law. The boundedness question is open.
* `extend_iff`, `target_den`, `target_injective`, `binary_residue`
  and `distinct_continuations` describe the continuation classes.
  `continuation_examples` verifies the two 40-digit examples.
  `not_periodic` and `regular_finite` prove the two language statements.
* `unique_class` and `unique_parameter` construct and identify the
  5-adic parameter for the alphabet {1, 2}. `match_length`, `zero_run`
  and `long_run` give the restrictions on its digits.

## Appendix and Table 3

All names in this section have prefix `Appendix.`.

* `taylor_error` and `C_error` justify the rational cosine computation.
  `exact_minima`, `total_error`, `circle_lower` and `arcs_lower` include
  both discrete minima, the interpolation error and the sharper lower
  bounds on the polynomial. `envelope` proves the interval bounds for
  the signed transform before taking absolute values.
* `Parameters.initial` and `Parameters.update` identify the integer
  iteration, including the two integer square roots.
  `Parameters.branch_eq` relates a row to the transfer operator.
  `Parameters.floor_action` gives the simultaneous update using the
  operators of (9). `Parameters.ratio_eq` identifies the checked ratio
  with the operator ratio in the table caption.
  `transfer_table_of_checks` deduces the three printed rows, including
  the strict upper bounds and maximizing pairs, from the explicit
  tests `small.test = true`, `large.test = true` and `uniform.test = true`.
* `clear_powers`, `strict_rates` and `normalized_exponents` give the
  rational comparisons for the rates. `logarithm_checks` gives the
  logarithmic bounds using 100 terms and a rational remainder.
  The roles of the level-19, level-27 and level-30 word checks appear in
  Sections 2 and 6 of this map.
