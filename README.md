# Counting powers of two with few odd decimal digits

Bogdan Dumitru

This project formalizes two statements from the version 3 manuscript. Read
`Challenge.lean` for the precise quantifiers and all the hypotheses.
`Solution.lean` supplies both proofs.

| Declaration | Bound | Remaining hypotheses |
| --- | --- | --- |
| `DecimalPowers.most_steps` | $O_K(X^{0.497853})$ | None |
| `DecimalPowers.individual` | $O_K(X^{0.504513})$ | `CountingV3.Projected.NumericalInputs` |

## What is counted

Fix a nonnegative integer $K$. Write $d(n)$ for the number of odd digits in
the ordinary decimal expansion of $n$. In the first theorem, outside a set
of $o(X)$ positive steps $a\le X$ with $5\nmid a$, the number of integers
$1\le j\le X$ with $b+aj\ge 1$ and $d(m2^{b+aj})\le K$ is at most
$C_K X^{0.497853}$. The exceptional set is chosen before the integer
translate $b$ and the natural multiplier $m$ with $5\nmid m$.
This is Corollary 3.3. Its exceptional set may contain step one.

The second theorem gives the deduction of Theorem 1.1 from analytic
hypotheses. Assuming the estimates specified below, for every real $X\ge 2$
the number of positive integers $n\le X$ with $d(2^n)\le K$ is at most
$C_K X^{0.504513}$. At $K=0$ every digit must be even. Neither result
settles finiteness. The sharper most-steps exponent $0.492762$ has a
separate conditional proof in the development and is outside this comparison.

## Proof and numerical evidence

Doubling makes the digit above position $i$ odd exactly when the original
digit at $i$ is at least five. This turns the digit restriction into a union
of masks. The proof splits the resulting words into lower and upper parts,
bounds carry multiplicities, and uses a Fourier majorant for the exponent
interval. For most steps, orthogonality and averaging over the units give
the required saving. The small gap between the per-mask exponent and the
displayed exponent absorbs the number of masks for fixed $K$.

For an individual step the proof estimates moments on five slope classes,
groups coincident frequencies before squaring, and uses the same word
difference in three correlations. `CountingV3/ThirdMoment.lean` treats
the five-place weights at order three. The six-place weights use order
$7/2$. `AliasHolder.lean` collects the infinite series by decimal residue
and applies Hölder with exponents $3/2$ and $3$.
`ReportRates.lean` checks the resulting constants with exact arithmetic.
`Series.lean`, `SeriesBounds.lean`, `SeriesModels.lean` and
`SeriesRows.lean` control truncation, reconstruct the residual on each
finite grid and prove the joint coefficient estimates. The cutoff may
depend on the grid. The constants in the final bound cannot.

### Where the individual proof starts

`NumericalInputs` states the analytic conclusions used from Appendices B–E.
The numerical programs make finite comparisons. The arguments in those
appendices that propagate the comparisons to every length, the construction
of the Fourier weights, and the error analysis for the programs remain
outside the formal proof. A successful Comparator run establishes the
conditional implication. It supplies no witness for `NumericalInputs`.

| Hypothesis in the challenge | Evidence in the manuscript and computational supplement |
| --- | --- |
| `LiftData`, `SupGrowth` | Appendix B gives the uniform shifted norms at orders 1, 2 and 7/2 and the supremum. See `check_subsqrt.out`, `pair.out`, `phi_ten.out` and `phi_zero.out`. |
| `Series.Digit` | Appendix B bounds the absolute Fourier mass per decimal residue by 1.795. See `carry_wiener.out`. |
| `FiveInputs` | Appendices B and C give the ordinary third moment, binary mass, lifted third moment and decimal alias moment. See `phi_ten.out` and `spline5.log`. |
| `PairGrid.Classes`, `SixInputs` | Appendices C and D give the positive majorant, its moments and the common slope cover. See `m6_mean.poly`, `abs35.out` and `verify_cover.out`. |
| `CorrelationEstimate` | Appendix E gives the three estimates. See `digit_cert.out`, `mu_corr.out` and `phi_corr.out`. |

For a multiple of five, enumerate the integer Fourier frequencies of
$|F_s|$ and take as masses the product weights from Section 5, combined at
each frequency. Their absolute summability gives the required series
representation. The sign of the Fourier exponent is immaterial after
reflecting the indices. The variable $z$ in `Series.total` is the frequency
minus the binary carry modulo $5^s$. Translating the index of the mass
function leaves its autocorrelation unchanged. The factor $5^{4s}$ in
the third correlation converts the normalized average and the three
normalized inner sums to counting measure.

For $s=6J$, a label of the finite polynomial is a tuple of $J$ frequencies
of the six-place majorant. The frequency is their base-$10^6$ sum, the
coefficient is the product of the coefficients, and its mass is the product
of their moduli. Repeated frequencies have separate labels. If that sum
is divisible by $10^s$, reduction modulo $10^6$ forces the first frequency
to be zero because its magnitude is less than $10^6$. Repeating proves
that all entries vanish. The deleted mass is therefore $|p_0|^J$.
The stated bounds allow a uniform multiplicative constant because the
manuscript uses big-O estimates. The finite slope classes may include
nonunits, which are ignored in every affine test.

The [version 2 preprint](https://hexagonmath.org/2612.03265v2) provides
the earlier carry method. The version 3 manuscript is a separate revision.
The computational supplement is in `v3/verification/` of
`bogdan27182/finiteness_power_of_two` at
`f7b9662b53c0f50f90deddb691de022f4dad1528`. The two trees can be checked
out independently. No C executable or numerical output is loaded by Lean.

## Reproduction

Use an unprivileged Linux account with Git, Elan, Bash and Bubblewrap.
From a fresh checkout with the pinned Lean and Mathlib versions, run

```sh
bash verify.sh cache
```

With a populated Mathlib cache, run `bash verify.sh`. The script runs
sandboxed `lake comparator`, exports the two named declarations from each
module, and runs `con-ron --verified --compare` on those exports. The
permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.
The two placeholders in `Challenge.lean` are the statements that Comparator
requires the solution to justify. The proof imports
`CountingV3/Statement.lean`, which repeats the definitions for independent
comparison. There is no import of the challenge in the solution.

The project follows the [Palomar contribution guide](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)
and pins a version in the [toolchain list](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json)
and [rendering list](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json).
The checks above are local. Registry review is a separate process.

## Use of generative AI

The author directed the investigation. Generative AI assisted with the
mathematical arguments, numerical programs and manuscript. OpenAI Codex
developed and ported Lean proofs, prepared the comparison and ran the
mechanical checks. The provenance and review status are in
`formalization.yaml`.
