# Version 3

For fixed $K$, Theorem 1.1 gives $S_K(X) \ll_K X^{0.504513}$. Theorem 1.2
gives $O(X^{0.492762})$ for each prescribed parity pattern outside a small
exceptional set of progression steps. The exceptional set can contain one.

Corollary 3.3 gives an independent bound of $O_K(X^{0.497853})$ for all
but $o(X)$ steps up to $X$ coprime to five. Lean checks the entire proof of
this corollary, including the passage to ordinary decimal digits.

## Proof files

* [Lean proofs](lean/README.md) reduce Theorem 1.2 to a finite certificate
  on 51,200 angular cells. For Theorem 1.1 and Corollary 6.2 they give
  a deduction from the five finite inputs in `IndividualCertificates`.
  This includes both slope moments, the projected quadratic estimate
  and the passage to ordinary decimal digits. The theorem
  `counting_even` specializes the conclusion to step one with every
  digit even. The block lengths, polynomial coefficients, comparison
  tables and numerical bounds for these inputs still need witnesses.
  Some of the sufficient tests may require very large blocks.
* [Computations](verification/README.md) cover the C programs, coefficient
  table, saved reports, and commands for repeating the large calculations.
  These programs check the conditions used in the paper. They do not
  discharge the different conditions in the Lean argument.

Run these commands from this directory.

```sh
make -C verification quick
bash lean/verify.sh cache
bash lean/verify.sh paper
```

See the [Lean audit](results/lean_audit.txt) for the actual theorem types,
the definitions of their hypotheses and the permitted axioms. The quick
numerical checks use the saved results for the large calculations.
