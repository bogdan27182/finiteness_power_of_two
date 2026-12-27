# Counting powers of two with few odd decimal digits

Lean 4 formalization of the mathematics of draft v8. The default target
is `Paper`. It never runs the sparse search or the bounded exponent
search. The guide `PROOF_MAP.md` covers the numbered equations, Sections
1–9 and the appendix.

## What Lean proves

The main declarations use the namespace `EvenPowerDigits.Paper`.

| Paper | Declaration | Finite input required from outside this build |
| --- | --- | --- |
| Theorem 1.1 | `counting` | None |
| Theorem 1.2 | `two_blocks` | None |
| Theorem 1.3 | `one_block` | None |
| Theorem 1.4 | `explicit_bounds` | None |
| Theorem 1.5, effective bound and finiteness for every H | `sparse_finiteness` | None |
| Theorem 1.5, list at weight at most 12 | `through_twelve_of_check` | `Search.through 12 = true` |
| Theorem 1.6, both inequalities | `bounded_of_empty` | `Search.nodes (10^21) 80 = ∅` |
| Abstract, list of five powers | `list_of_empty` | Same empty level |
| Abstract, restrictions on any further solution | `further_of_checks` | Both finite inputs above |

A successful large exponent must give a node at level 80. The proof
covers the exponents below 320 by a direct kernel check. The finite inputs
are theorem hypotheses and are never introduced as axioms. The auxiliary
numerical claims about the depth-27 imbalance, the depth-30 vector and
the precise iterates in Table 3 are treated as described in the proof map.
The analytic results use independently checked witnesses. Unrestricted
finiteness remains open.

## Check the proofs

Lean 4.33.1 and Mathlib v4.33.1 are pinned in the toolchain and manifest.
With Elan, Git, Bash and a C toolchain installed, run these commands from
the directory containing `lakefile.toml`.

```sh
bash verify.sh cache
bash verify.sh paper
```

The cache step downloads the Mathlib imports. The second command builds
the mathematics and checks the transitive axiom dependencies of every
imported project declaration. Its equivalent direct commands are

```sh
lake build +Paper +AuditSupport
lake env lean AuditPaper.lean
```

A plain `lake build` builds the mathematics. The separate audit rejects
proof holes, project axioms and compiled decisions. It allows only
`propext`, `Classical.choice` and `Quot.sound`. The output includes the
theorem statements and reports 309 project modules, 7,231 declarations
and 6,269 theorems including generated lemmas.

[Read the saved audit](../results/lean_audit.txt) or see the
[section-by-section proof map](PROOF_MAP.md).
