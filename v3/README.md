# Version 3

For each fixed $K$, Theorem 1.1 bounds the number of positive $n \le X$
for which $2^n$ has at most $K$ odd decimal digits by $O_K(X^{0.504513})$.
Theorem 1.2 and Corollary 3.3 concern exponents in arithmetic
progressions. In both results the exceptional steps may include one.

## Numerical results and Lean proofs

| Result | Where to check the bound | Lean statement and assumptions |
| --- | --- | --- |
| Theorem 1.1, $0.504513$ | [Five slope classes](verification/results/verify_cover.out) and [final interval bounds](verification/results/check_five.out) from Appendix D.4, using the estimates in Appendices A–E | [`DecimalPowers.individual`](palomar/Solution.lean) assumes [`CountingV3.Projected.NumericalInputs`](palomar/Challenge.lean). |
| Theorem 1.2, $0.492762$ for most steps | [Angular bounds](verification/results/fine.out) in Appendix A and [exponent and exceptional proportion](verification/results/check_steps.out) in Section 3 | [`most_steps` and `most_steps_sharp`](lean/CountingV3.lean) assume [`Disc.Certificate`](lean/CountingV3/DiscCertificate.lean). |
| Corollary 3.3, $0.497853$ for most steps | The second-moment argument in Section 3 | [`DecimalPowers.most_steps`](palomar/Solution.lean) has no numerical hypotheses. |

The angular report covers 25,600 cells on the half-circle. Reflection
gives the 51,200 cells on the full circle in the Lean statement.

## Numerical checks

From the repository root, run `make -C v3/verification quick`. This
recomputes the small comparisons and checks thresholds in the saved
reports for the large calculations. The [verification guide](verification/README.md)
gives the commands to rerun those calculations.

## Appendix F (Lean 4.37.1)

The [Lean guide](palomar/README.md) lists the estimates in `NumericalInputs`
and the reports for each one. The C programs check finite comparisons.
The paper gives the error analysis and the arguments extending these
comparisons to all lengths.

To check the two statements on Linux with Git, Elan, Bash and Bubblewrap,
run the following command from the repository root.

```sh
bash v3/palomar/verify.sh cache
```

The script compares the statements in [Challenge.lean](palomar/Challenge.lean)
with the proofs in [Solution.lean](palomar/Solution.lean) using Comparator
and the independent con-ron kernel.

## Finite grid estimates (Lean 4.33.1)

The [Lean 4.33.1 project](lean/README.md) includes the grid reduction
for Theorem 1.2. It also contains an alternative deduction of
Theorem 1.1 from `IndividualCertificates`. The C reports do not supply
witnesses for these alternative tests.

Run `make lean-cache` and `make lean` from the repository root to reproduce
the [saved audit](results/lean_audit.txt) for this project. It imports
selected modules from `v2/lean/`.
