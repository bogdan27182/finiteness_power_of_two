# Counting powers of two with few odd decimal digits

Bogdan Dumitru

For fixed $K$, let $S_K(X)$ count the positive integers $n \le X$ for which
$2^n$ has at most $K$ odd decimal digits. Finiteness for $K=0$ remains open.

| Version | Counting bound in the paper | Proof files |
| --- | --- | --- |
| [v2](v2/README.md) | $S_K(X) \ll_K X^{0.55635}$ | [Lean](v2/lean/README.md), [certificates](v2/certificates/), [searches](v2/searches/) |
| [v3](v3/README.md) | $S_K(X) \ll_K X^{0.504513}$ | [Partial Lean formalization](v3/lean/README.md), [numerical verification](v3/verification/README.md) |

For most progression steps coprime to five, the v3 Lean proof establishes
$O_K(X^{0.497853})$ without any external input. Step one may be exceptional.
Lean reduces the sharper most-steps exponent $0.492762$ to finite
comparisons on a fixed grid. The proof of the individual exponent
$0.504513$ derives the two slope moments from finite block tests. It still
requires two estimates for arbitrary lengths in Section 6. The block
tests are sufficient conditions whose numerical values remain unchecked.

## Checks

From the repository root, run `make check` for the short numerical checks in
both versions. Run `make lean-cache` once and `make lean` for the v3 proof
build and axiom audit. Run `make -C v2 lean-cache` and `make -C v2 lean` to
check the earlier paper separately.

The complete v2 tree is preserved in `v2/` as it appeared at commit
`5f4f10bdcc48`. The v3 Lean project imports selected modules from that tree.
