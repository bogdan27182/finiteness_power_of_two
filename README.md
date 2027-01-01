# Counting powers of two with few odd decimal digits

Bogdan Dumitru

For a fixed integer $K \ge 0$, let $S_K(X)$ count the positive integers
$n \le X$ for which $2^n$ has at most $K$ odd decimal digits.
When $K=0$ every digit must be even. Whether there are finitely many
such powers remains open.

| Version | Bound for fixed $K$ | Programs and proofs |
| --- | --- | --- |
| [Version 3](v3/README.md) | $S_K(X) \ll_K X^{0.504513}$ | [Computational supplement](v3/verification/README.md) · [Lean comparison](v3/palomar/README.md) |
| [Version 2](v2/README.md) | $S_K(X) \ll_K X^{0.55635}$ | [Lean](v2/lean/README.md) · [Certificates](v2/certificates/) · [Searches](v2/searches/) |

## Version 3

The [Lean proof](v3/palomar/Solution.lean) of the bound with exponent
$0.504513$ assumes the analytic estimates listed in Appendix F.
Appendices B–E combine finite computations with arguments that extend
the estimates to all lengths. These steps remain outside Lean.

For arithmetic progressions, count indices $1 \le j \le X$ for
which $b+aj$ is positive and $2^{b+aj}$ has at most $K$ odd digits.
For all but $o(X)$ positive steps $a \le X$ coprime to five, the paper
bounds this count by $O_K(X^{0.492762})$ uniformly in the integer $b$.
Step one may be exceptional. The corresponding Lean result assumes a
finite grid certificate. Lean proves the exponent $0.497853$ for most
steps without external numerical hypotheses.

## Verification

Run these commands from the repository root.

| Command | What it checks |
| --- | --- |
| `make check` | Runs the short checks for both versions, including thresholds in the saved v3 reports. |
| `bash v3/palomar/verify.sh cache` | Checks the two Lean statements in Appendix F with Comparator and con-ron. |
| `make lean-cache` followed by `make lean` | Audits the Lean 4.33.1 proofs, including the grid reduction for Theorem 1.2. |

The short checks require Python 3.9 or later, GNU Make, GCC with OpenMP,
MPFR and GMP. See the [verification guide](v3/verification/README.md)
for the separate commands and hardware requirements to recompute the
large comparisons. The [Lean guide](v3/palomar/README.md) describes the
Linux environment for Comparator.
