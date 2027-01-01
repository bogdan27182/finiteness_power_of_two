# Version 3

For each fixed $K$, Theorem 1.1 bounds the number of positive $n \le X$
for which $2^n$ has at most $K$ odd decimal digits by $O_K(X^{0.504513})$.
The two most-steps estimates allow an exceptional set that may contain one.

## Revisions cited in the paper

| Material | Revision | Contents |
| --- | --- | --- |
| [Computational supplement](https://github.com/bogdan27182/finiteness_power_of_two/tree/f7b9662b53c0f50f90deddb691de022f4dad1528/v3/verification) | `f7b9662b53c0` | C programs, coefficient table, saved reports and reproduction commands |
| [Lean formalization](https://github.com/bogdan27182/finiteness_power_of_two/tree/3622150c6145ba0be5de468294a7fa9e2712605a) | `3622150c6145` on `palomar` | Standalone Lean 4.37.1 project with the two statements in Appendix F |

## Numerical checks

From the repository root, run `make -C v3/verification quick`. This
recomputes the small comparisons and checks thresholds in the saved
reports for the large calculations. The [verification guide](verification/README.md)
gives the commands to rerun those calculations.

## Lean statements in Appendix F

The [challenge](https://github.com/bogdan27182/finiteness_power_of_two/blob/3622150c6145ba0be5de468294a7fa9e2712605a/Challenge.lean)
states all hypotheses. The [solution](https://github.com/bogdan27182/finiteness_power_of_two/blob/3622150c6145ba0be5de468294a7fa9e2712605a/Solution.lean)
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

To check the two statements from a full clone, run the following commands
from the repository root on Linux with Git, Elan, Bash and Bubblewrap.
Use a fresh directory for the separate checkout.

```sh
git worktree add --detach ../counting-lean 3622150c6145ba0be5de468294a7fa9e2712605a
bash ../counting-lean/verify.sh cache
```

This runs Lean's Comparator and the independent con-ron kernel.
Both accepted the statements at the cited revision.

## Additional Lean proofs on main

The [Lean 4.33.1 project](lean/README.md) includes the reduction of
Theorem 1.2, exponent $0.492762$, to `Disc.Certificate` on a grid of
51,200 angular cells. It also contains an alternative deduction of
Theorem 1.1 from `IndividualCertificates`. The C reports do not supply
witnesses for these alternative tests.

Run `make lean-cache` and `make lean` from the repository root to reproduce
the [saved audit](results/lean_audit.txt) for this project. It imports
selected modules from `v2/lean/`.
