# Version 3 Lean proofs

## What the kernel proves

For each fixed $K$, outside $o(X)$ positive steps $a \le X$ coprime to five,
at most $O_K(X^{0.497853})$ indices $1 \le j \le X$ have $b+aj \ge 1$ and
at most $K$ odd digits in $m2^{b+aj}$. This holds simultaneously for every
integer $b$ and every positive $m$ coprime to five. Step one may be exceptional.

The [public statements](CountingV3.lean) use namespace `CountingV3.Paper`.
The [saved audit](../results/lean_audit.txt) prints the types, the definitions
of the remaining hypotheses, and the transitive axiom dependencies.

| Statement | Declaration | Hypotheses still to prove in Lean |
| --- | --- | --- |
| Corollary 3.3, any fixed digit budget | `most_steps_fixed_K` | None |
| Corollary 3.3, every digit even, multiplier one | `most_steps_even` | None |
| Theorem 1.1, original problem, exponent $0.504513$ | `counting` | `PairGrid.Classes`, `Slope.LiftData`, `Weighted.Data G`, `Slope.Remaining` |
| Theorem 1.2, most steps, exponent $0.492762$ | `most_steps` | `Disc.Certificate` (finite) |
| Fixed $K$ on most progressions, exponent $0.492762$ | `most_steps_sharp` | `Disc.Certificate` (finite) |
| Corollary 6.2, individual patterns and their number | `individual_patterns`, `distinct_patterns` | `PairGrid.Classes`, `Slope.LiftData`, `Weighted.Data G`, `Slope.Remaining` |

Theorem 1.2 requires only inequalities on a fixed grid. Theorem 1.1 and
Corollary 6.2 also need two estimates at arbitrary lengths in Section 6. The Lean
build reads no external numerical reports. A successful audit checks
the deductions and lists the assumptions. It leaves the numerical values
of the grids unverified.

## Reproduce the checks

Use Elan, Git, Bash and a C toolchain. The project pins Lean and Mathlib to
v4.33.1. Keep the two version directories together. Lake imports the
previous project's sources from `../../v2/lean/`.

```sh
bash verify.sh cache
bash verify.sh paper
```

The second command runs `lake build +CountingV3 +AuditSupport` followed by
`lake env lean Audit.lean`. The audit checks all declarations in each
imported v3 and v2 mathematics module. It permits only `propext`,
`Classical.choice` and `Quot.sound`. It rejects extra axioms, proof holes
and compiled decisions. The proof of Corollary 3.3 reads no numerical files.

## Map of the proof

All module names below refer to files in `CountingV3/`.

### Decimal words and transfer

* `Digits.lean` proves the exact parity-pattern equivalence and counts
  possible masks. The carry bound follows from the v2 theorem
  `Statements.largest_uniform` with $r=2.500001>5/2$.
* `Cycle.lean` separates the lower and upper words and absorbs the multiplier
  in an exponent shift. `Reciprocal.lean` proves the inverse-frequency
  congruence by comparing two upper words over the same lower word.
  `Fourier.lean` removes the common phase and sums over lower words.
* `Fejer.lean` and `Window.lean` use the odd factor $5^{2t-1}$ of the
  period. Inverting the step modulo this factor handles even steps directly.
  The factor four moves into the coefficient permutation. Shortening the
  kernel by twelve base-five places puts its phases within a sixth of a
  turn. `Reduction.lean` proves `CountingV3.transfer` for $3\le p\le4$.

### Most steps

* `Multiplicity.lean` bounds frequency multiplicities by $\gcd(5^t,h)$
  and sums their $1/q$ powers. `Average.lean` applies Minkowski's inequality.
  `Transfer.lean` applies Markov's inequality and transfers the exceptional
  set through the permutation of units.
* `Parseval.lean` proves the second moment exactly by finite orthogonality.
  It proves the transform bound at $1.58114$ and the pattern result at
  $p=3.51295$ with exponent $0.4978529$ and exceptional base $0.999998$.
  `Density.lean` sums over masks and passes from residue classes to steps
  $a\le X$. The strict gap absorbs the mask count for every fixed $K$.
* `Disc.lean` applies Jensen's formula to a product of rotations of the
  analytic family. Weighted AM–GM gives the norm at the center. This proof
  handles the boundary exponents one and two on the same circle.
  `Deform.lean` identifies the central value with the required transform.
* `Weighted.lean`, `FirstArc.lean`, `Renewal.lean` and `SecondArc.lean`
  give the two boundary estimates. For the second one, a comparison of
  carry masses at lengths 19 and 20 propagates by positivity.
  `Boundary.lean` accounts for the visits of the rotations to each cell.
* `Chord.lean`, `Angular.lean`, `Spatial.lean` and `Knots.lean` bound
  interpolation errors over the full cells. `FirstGrid.lean` uses 1,601
  knots. `SecondGrid.lean` uses the odd frequencies at depth 20.
  `DiscCertificate.lean` deduces the shift-zero transform bound at 1.5379
  for every carry and length from 51,200 angular cells on the full circle.
  The C computation reports rates for a half-circle. Its output has
  not been converted to witnesses for `Disc.Certificate`.

### Individual steps

* `Logs.lean` checks rational bounds on logarithms with the v2 series and
  kernel arithmetic. `Scales.lean` handles both floors and the exponents.
  `Contractions.lean` checks all eleven scalar contraction tests and
  the projection ratio.
* `Optimization.lean` uses two nonnegative rational multipliers per row.
  For $0\le w\le 1$, $\min(0,z)\le wz$. The second multiplier uses the
  inequality defining a feasible block fraction. Adding these inequalities
  leaves nonpositive coefficients of the two nonnegative variables. Lean
  checks $F(y)<\log R-0.000004$ on every row without using rounded maxima.
* `Lift.lean` proves the binary filter, periodicity and the exact splitting
  formula. `LiftWords.lean` splits translated words, computes the slope
  of the reciprocal frequency and proves the affine congruence.
* `Completion.lean` bounds the interval using a positive kernel of width
  $5^{\max(0,k-2)}$ and a factor 100. This allows uncentered phases.
  `Projection.lean` proves the cardinality of every fiber and the contraction
  of moments under averaging. `RawMoments.lean` normalizes the main and
  projected terms and the simultaneous bound over carries and shifts.
* `Slopes.lean` carries a set of slopes through extensions of the word.
  `Moments.lean` applies Hölder and Cauchy–Schwarz on each set.
  `Levels.lean` covers the five classes by at most $5(l+1)(2l+1)$ sets.
  It records both the integer level and a length attaining the largest
  normalized weight. Markov's inequality at that length bounds the set.
* `Lengths.lean` proves the comparison for the projected error, treating
  $k=0$ separately. It bounds the total rounding loss in the logarithm by
  two. `Blocks.lean` appends the three remaining blocks and sums the cover.
  `Individual.lean` absorbs polynomial losses using the strict gap.
* `Cells.lean` and `TwoPlaces.lean` prove a two-place bound by integer
  comparisons and the v2 cosine envelopes. `Extension.lean` applies it to
  the extra digits. `Stripping.lean` and `Valuation.lean` group nonzero
  frequencies by their exact five-adic valuation and sum the resulting
  geometric series.
* `Counting.lean` sums over masks and covers bounded real cutoffs. The
  result uses ordinary digits of $2^n$ as in Theorem 1.1.
* `Patterns.lean` proves the bound for every step and multiplier coprime
  to five, uniformly over starting points, conditional on the same uniform
  sum used for Theorem 1.1. Summing over the fibers of the mask gives the
  lower bound with exponent $0.495487$ for the number of patterns.

### Remaining inputs for Theorem 1.1

`PairGrid.Classes` specifies a cover at precision $5^8$, parameters from
Table 1, and finite two-place comparisons. `PairGrid.lean` controls the
interpolation error in the product of the comparison function and the
centered two-place sum. `PairCarry.lean` computes the next carry and
reduces the phase to bounded residues. `PairRows.lean` iterates the
endpoint comparisons. `Pointwise.lean` deduces the bound $H b^j$ for all
lengths, carries and shifts. The table uses an unrestricted grid size
and the entire low residue as the state. The saved C reports do not
provide Lean witnesses for these tables.

### Slope moments from finite comparisons

`Slope.LiftData` requires three finite tests at orders 1, 2 and 7/2.
`LiftGrid.lean` proves that one block per order suffices. The mesh covers
the fractional shift and includes a Lipschitz error. `Variation.lean`,
`Spectral.lean` and `ShiftMax.lean` control the maximum Fourier
coefficient over shifts separately at each frequency by finite variation
and Parseval. This avoids differentiation at the zeros of the digit
product. The projection in `HighPass.lean` averages over the final digits.
`OrdinarySplit.lean` keeps the translate of the lower word through each
split. The moment induction in `OrdinaryMoment.lean` gives
`ordinary_uniform` in `Ordinary.lean`, with rate $3.95541$.

`Weighted.Data G` requires a finite signed frequency table for each of
the five rows. Its block length is at least eight decimal places.
`Alphabet.lean` keeps representations separate when
their integer sums coincide. The tests in `BlockData.lean` and
`Positive.lean` record the polynomial majorant, conjugate symmetry,
mass in binary classes, the transform moment, a uniform affine bound
and the contribution from zero frequencies. `BlockMoment.lean` proves
the moment induction with the initial zero frequencies removed.
`ZeroMoment.lean` restores them. `BlockMajor.lean` filters the majorant
by the binary characters. `BlockTail.lean` bounds a final incomplete
block. The conclusion `maximal_uniform` in `Maximal.lean` gives a
simultaneous majorant for every carry and shift, with rate $4.17643$.

These finite conditions include choices of block lengths, grids and
coefficients. The formalization proves sufficiency. It does not construct
these data. The tests differ from the ones used in the appendices.
A direct grid at a long block length can be prohibitively large. The
saved C reports do not establish the new tests.

### The projected quadratic term

`KernelBand.lean` expands the short kernel into integer frequencies
and checks their coefficients. `ProjectedModes.lean` identifies the
frequencies surviving the projection. `QuadraticPhase.lean` and
`SharedFrequency.lean` expand each prefix at a common Fourier index.
`TwistBound.lean` adds contributions at that index before squaring.
`ThreeFactors.lean` deduces the projected estimate from the nonnegative
three-factor bound of Section 6.

`LowIndices.lean` proves that a residue and the sign determine the
kernel frequency. `LowProduct.lean` uses Hölder with exponents
$166/43$ and $4.15$ for the two factors in the second moment.
`SliceRate.lean` bounds the geometric sum by 35. `SumPrefixes.lean`
combines these results with the ordinary slope moment.
`Remaining.lean` supplies all three inputs of `PairGrid.Moments`.

The analytic hypothesis `Slope.Remaining` asks for a constant $D$ and
`Projected.Profiles D`. For each $0<k\le j$ the same nonnegative array
$U$ on residues modulo $5^k$ must satisfy both bounds below. In the
paper the array comes from absolute Fourier coefficients in a prescribed
residue class. Write $w$ for the valuation and $s=k-w$.

* The order-$4.15$ norm of `sigma` on unit slopes, with nonunits set
  to zero, is at most $D(1.81\cdot 2.500032)^w 4.7163^s$.
* For every fixed prefix and kernel frequency, `Prefix` bounds the
  norm over extensions by the low weights times
  $D(2.500001\sqrt{2.56365})^{i-j+w}3.27045^{2(j-k)}$.

Both bounds range over arbitrary lengths. There is also a second
proof of the implication to Theorem 1.1, described below.

### Reduction to a common coefficient array

`counting_of_expansion` takes the same finite inputs as `counting`,
an additional finite upper test `SupGrid`, and the structural hypothesis
`Projected.Tables M D` of `HighExpansion.lean`. The latter requires, for every
pair of lengths, one common array satisfying the following conditions.

1. Its lower residues after removing the initial power of ten are
   dominated by mixtures of signed block tables as in `AliasMass.lean`.
   The total mixture weight is at most $D 1.81^w$.
2. For $j=k$ it bounds the Fourier supremum. For $j>k$ a mixture of
   upper frequency tables must dominate the Fourier supremum in each
   lower residue. Each table must allow the positive expansion of the
   resulting word sum specified in `HighMixture.lean`.

`BlockMoment.lean` proves a uniform contraction with a constant that
depends on block length and rates but is independent of the number of
signed frequencies. `LowContraction.lean` specializes this to order
4.15. This variant uses a transform test of order 7/2 at 1.96 and a
pointwise test at 5.634. The paper uses order 3 for this weight.
`AliasLift.lean` peels the first $w$ places, `AliasBound.lean` controls
the mixture and the incomplete block, and `AliasMoment.lean` derives
the required moment of `sigma`.

`Correlations.lean` proves the one-block inequality with one common
difference and exponents $3,3,6,6$. `BlockNorm.lean` keeps counting
measure on the frequency and probability measure on the slope.
`EndBlock.lean` bounds the final word using the carry count and the
second moment. `BlockIteration.lean` iterates the affine inequality
over any finite positive decomposition, allowing an incomplete block.
`Terminal.lean` proves the endpoint $j=k$ from the Fourier supremum.

`HighIdentity.lean` computes both upper arguments in the residue ring.
`HighLinear.lean` proves that all six required multipliers are units
in the affine expansion once the number of fixed digits reaches the
block length. `HighExpansion.lean` peels the two lifts, combines their
branches with the upper frequency table and proves `Splits` from `Upper`.

The remaining mathematical task for this route is to construct
`Tables` from the actual Fourier coefficients for arbitrary lengths.
This includes the common array, domination on the lower residues and
the decomposition of the nonlinear arguments on the upper digits.
A separate finite test at each length would leave an infinite family
of proof obligations. The current development gives no finite
certificate for `Tables`.

### Independent proof of the valuation sum

The paper extends by long blocks at cost $4.6696$ per place. Lean uses pairs
of places for this step. For each of the 500 closed intervals of length
$1/20$ covering $[0,25]$, the kernel checks an upper bound on $\Phi_2$
in units of $10^{-4}$. It then checks all 20 unit slopes modulo 25 and
all four binary classes. The packed integer in `Cells.lean` supplies
candidate bounds. The kernel checks each against the rational cosine
envelopes at resolutions 2000 and 200 and verifies the row sums separately.

Thus two extra places cost at most $34.2225=5.85^2$. A single unpaired
place costs at most 15. The branch weights at valuation $v$ sum to at most
$3^v$, and the extension count costs $O(2.500001^v)$. For $p=3.82255$,
`tail_lt` proves
\[
  \frac{3\cdot 2.500001\cdot 5.85^{p-1}}{5 R(p)}<1 .
\]
This gives `uniform_sum` directly from `Balanced`. The two-place
bound only handles the valuation sum. The estimates needed on the
balanced blocks remain as described above.
