# Version 3

For fixed $K$, Theorem 1.1 gives $S_K(X) \ll_K X^{0.504513}$. Theorem 1.2
gives $O(X^{0.492762})$ for each prescribed parity pattern outside a small
exceptional set of progression steps. The exceptional set can contain one.

Corollary 3.3 gives an independent bound of $O_K(X^{0.497853})$ for all
but $o(X)$ steps up to $X$ coprime to five. Lean checks the entire proof of
this corollary, including the passage to ordinary decimal digits.

## Proof files

* [Lean proofs](lean/README.md) reduce Theorem 1.2 to a finite certificate
  on 51,200 angular cells. For Theorem 1.1 they cover the transfer,
  completion, both slope moments from finite tests, the shared frequency
  calculation, summation over valuations and the final counting argument.
  Two analytic bounds remain in [SumPrefixes.lean](lean/CountingV3/SumPrefixes.lean).
  They concern the low digits and extensions of a prefix. An alternative
  reduction proves both from conditions on a common coefficient array.
  Constructing this array for arbitrary lengths remains open in Lean.
  The new block tests differ from the tests
  in the C supplement. Their numerical values have yet to be verified.
* [Computations](verification/README.md) cover the C programs, coefficient
  table, saved reports, and commands for repeating the large calculations.
  The Lean build does not use C output as proof.

Run these commands from this directory.

```sh
make -C verification quick
bash lean/verify.sh cache
bash lean/verify.sh paper
```

See the [Lean audit](results/lean_audit.txt) for the actual theorem types,
the definitions of their hypotheses and the permitted axioms. The quick
numerical checks use the saved results for the large calculations.
