# Version 3

For each fixed $K$, Theorem 1.1 bounds the number of positive $n \le X$
for which $2^n$ has at most $K$ odd decimal digits by $O_K(X^{0.504513})$.
Theorem 1.2 and Corollary 3.3 concern exponents in arithmetic
progressions. In both results the exceptional steps may include one.

## Proof materials

| Directory | Contents |
| --- | --- |
| [verification/](verification/README.md) | C programs, coefficient table, saved reports and reproduction commands |
| [palomar/](palomar/README.md) | Lean 4.37.1 project with the two statements in Appendix F |
| [lean/](lean/README.md) | Earlier Lean 4.33.1 development, including the grid reduction for Theorem 1.2 |

## Evidence for each result

| Result | Where to check the bound | Lean statement and assumptions |
| --- | --- | --- |
| Theorem 1.1, $0.504513$ | [Five slope classes](verification/results/verify_cover.out) and [final interval bounds](verification/results/check_five.out) from Appendix D.4, using the estimates in Appendices A–E | [`DecimalPowers.individual`](palomar/Solution.lean) assumes [`CountingV3.Projected.NumericalInputs`](palomar/Challenge.lean). |
| Theorem 1.2, $0.492762$ for most steps | [Angular bounds](verification/results/fine.out) in Appendix A and [exponent and exceptional proportion](verification/results/check_steps.out) in Section 3 | [`most_steps` and `most_steps_sharp`](lean/CountingV3.lean) assume [`Disc.Certificate`](lean/CountingV3/DiscCertificate.lean). |
| Corollary 3.3, $0.497853$ for most steps | The second-moment argument in Section 3 | [`DecimalPowers.most_steps`](palomar/Solution.lean) has no numerical hypotheses. |

The angular report covers 25,600 cells on the half-circle. Reflection
gives the 51,200 cells on the full circle in the Lean statement. The
reported numerical bounds are separate from the formal proof.

## Numerical checks

From the repository root, run `make -C v3/verification quick`. This
recomputes the small comparisons and checks thresholds in the saved
reports for the large calculations. The [verification guide](verification/README.md)
gives the commands to rerun those calculations.

## Lean statements in Appendix F

The [challenge](palomar/Challenge.lean) states all hypotheses.
The [solution](palomar/Solution.lean) proves both declarations.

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

The [Lean 4.33.1 project](lean/README.md) includes the grid reduction
for Theorem 1.2. It also contains an alternative deduction of
Theorem 1.1 from `IndividualCertificates`. The C reports do not supply
witnesses for these alternative tests.

Run `make lean-cache` and `make lean` from the repository root to reproduce
the [saved audit](results/lean_audit.txt) for this project. It imports
selected modules from `v2/lean/`.
