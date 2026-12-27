# Version 3 Lean proofs

## What the kernel proves

For each fixed $K$, outside $o(X)$ positive steps $a \le X$ coprime to five,
at most $O_K(X^{0.497853})$ indices $1 \le j \le X$ have $b+aj \ge 1$ and
at most $K$ odd digits in $m2^{b+aj}$. This holds simultaneously for every
integer $b$ and every positive $m$ coprime to five. Step one may be exceptional.

The [public statements](CountingV3.lean) use namespace `CountingV3.Paper`.
The [saved audit](../results/lean_audit.txt) prints the types, the definitions
of the analytic hypotheses, and the transitive axiom dependencies.

| Statement | Declaration | Hypotheses still to prove in Lean |
| --- | --- | --- |
| Corollary 3.3, any fixed digit budget | `most_steps_fixed_K` | None |
| Corollary 3.3, every digit even, multiplier one | `most_steps_even` | None |
| Theorem 1.1, original problem, exponent $0.504513$ | `counting` | `BlockEstimate`, `ValuationEstimate` |
| Theorem 1.2, most steps, exponent $0.492762$ | `most_steps` | `TransformBound 1.5379` |

The hypotheses in the last two rows are analytic bounds over arbitrary lengths.
The computations in `../verification/` check finite inequalities used in the
manuscript. Running those computations cannot supply Lean proofs of these
hypotheses.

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
* For Theorem 1.2, `TransformBound 1.5379` is the shift-zero case of
  Theorem 3.1. Its proof by complex interpolation and the boundary estimates
  in Section 3 and Appendix A remain outside Lean.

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
* `Individual.lean` states the two remaining estimates. `BlockEstimate`
  bounds the sum over unit frequencies by the largest block contribution
  times a polynomial. It requires the slope moments and projected quadratic
  estimate of Sections 4–6. `ValuationEstimate` reduces nonunit frequencies
  to shifted unit sums using the lift split and the cost of the extra digits.
  Lean proves the optimization, absorption of polynomial factors, and
  summation over valuations from these estimates.
* `Counting.lean` sums over masks and covers bounded real cutoffs. The
  result uses ordinary digits of $2^n$ as in Theorem 1.1.
