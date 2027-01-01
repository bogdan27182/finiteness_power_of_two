# Counting powers of two with few odd decimal digits

Bogdan Dumitru

Let $S_K(X)$ count the positive integers $n \le X$ for which $2^n$ has at
most $K$ odd decimal digits. The case $K=0$ asks for powers of two whose
digits are all even. Whether there are finitely many remains open.

This repository contains the numerical programs, saved results and Lean
proofs for two versions of the paper.

| Version | Bound for fixed $K$ in the paper | Proof materials |
| --- | --- | --- |
| [Version 3](v3/README.md) | $S_K(X) \ll_K X^{0.504513}$ | [Computational supplement](v3/verification/README.md) · [Lean comparison](https://github.com/bogdan27182/finiteness_power_of_two/tree/3622150c6145ba0be5de468294a7fa9e2712605a) |
| [Version 2](v2/README.md) | $S_K(X) \ll_K X^{0.55635}$ | [Lean](v2/lean/README.md) · [Certificates](v2/certificates/) · [Searches](v2/searches/) |

## What Lean proves for version 3

For the **individual bound** $0.504513$, Lean proves the deduction from
the analytic estimates in Appendix F. The paper uses finite computations
and arguments in Appendices B–E to establish these estimates at every
length. That part of the proof remains outside Lean.

For **most progression steps** coprime to five, Lean proves the exponent
$0.497853$ for every fixed digit budget without external numerical
hypotheses. The sharper exponent $0.492762$ has a separate Lean proof
conditional on a finite grid certificate. The exceptional set in both
results may contain step one.

## Reproduce the checks

Run `make check` at the repository root for the short numerical checks in
both versions. The [verification guide](v3/verification/README.md) lists
the dependencies and commands for recomputing the larger comparisons.

The [version 3 guide](v3/README.md) gives the two revisions cited by the
paper and explains how to check the Lean statements on the `palomar`
branch. The [earlier Lean development](v3/lean/README.md) on `main`
also includes the finite grid reduction for the sharper most-steps result.

The directory `v2/` preserves the full tree of the
[original revision](https://github.com/bogdan27182/finiteness_power_of_two/tree/5f4f10bdcc48e3006305271946aec8530339a187).
