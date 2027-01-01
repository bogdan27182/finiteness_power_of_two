# Version 3

For each fixed $K$, Theorem 1.1 bounds the number of positive $n \le X$
for which $2^n$ has at most $K$ odd decimal digits by $O_K(X^{0.504513})$.
The two most-steps estimates allow an exceptional set that may contain one.

## Proof materials

| Directory | Contents |
| --- | --- |
| [verification/](verification/README.md) | C programs, coefficient table, saved reports and reproduction commands |
| [palomar/](palomar/README.md) | Lean 4.37.1 project with the two statements in Appendix F |
| [lean/](lean/README.md) | Earlier Lean 4.33.1 development, including the grid reduction for Theorem 1.2 |

## Numerical checks

From the repository root, run `make -C v3/verification quick`. This
recomputes the small comparisons and checks thresholds in the saved
reports for the large calculations. The [verification guide](verification/README.md)
gives the commands to rerun those calculations.

## Lean statements in Appendix F

The [challenge](palomar/Challenge.lean)
states all hypotheses. The [solution](palomar/Solution.lean)
proves both declarations.

| Declaration | Result | Assumptions |
| --- | --- | --- |
| `DecimalPowers.most_steps` | Corollary 3.3, exponent $0.497853$ | None |
| `DecimalPowers.individual` | Theorem 1.1, exponent $0.504513$ | `CountingV3.Projected.NumericalInputs` |

The individual proof uses the third moment and the decimal alias bound for
the five-place weights, the six-place slope bounds and three correlations.
The analytic hypotheses include estimates at unbounded lengths. The C
programs supply finite comparisons. The paper gives the error analysis and
the arguments extending these comparisons to all lengths.

To check the two statements on Linux with Git, Elan, Bash and Bubblewrap,
run the following command from the repository root.

```sh
bash v3/palomar/verify.sh cache
```

This runs Lean's Comparator and the independent con-ron kernel.
Both accepted the statements in the project preserved here.

## Additional Lean proofs

The [Lean 4.33.1 project](lean/README.md) includes the reduction of
Theorem 1.2, exponent $0.492762$, to `Disc.Certificate` on a grid of
51,200 angular cells. It also contains an alternative deduction of
Theorem 1.1 from `IndividualCertificates`. The C reports do not supply
witnesses for these alternative tests.

Run `make lean-cache` and `make lean` from the repository root to reproduce
the [saved audit](results/lean_audit.txt) for this project. It imports
selected modules from `v2/lean/`.
