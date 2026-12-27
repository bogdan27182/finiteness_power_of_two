# Counting powers of two with few odd decimal digits

Bogdan Dumitru

## Version 3

For each fixed integer $K \ge 0$, the number of exponents $1 \le n \le X$
for which $2^n$ has at most $K$ odd decimal digits is $O_K(X^{0.504513})$.
For all but $o(X)$ steps $1 \le a \le X$ coprime to five, at most
$O(X^{0.492762})$ positive exponents $b+aj$ with $1 \le j \le X$ give
powers of two with only even digits, uniformly in $b$. Step one may be
exceptional. Finiteness remains open.

The [computational supplement](v3/verification/README.md) maps the proofs in
Appendices A–E to the C programs, coefficient table and numerical reports.
Run the short checks from the repository root with GCC, GNU Make, OpenMP,
MPFR 4.2 or newer and GMP installed.

```sh
make -C v3/verification quick
```

The short checks read the saved reports for the large calculations.
The supplement gives separate commands to repeat those calculations.
The Lean proofs and the remaining instructions below concern version 2.

## Version 2

For every fixed $K \ge 0$, the number of exponents $1 \le n \le X$ for which
$2^n$ has at most $K$ odd decimal digits is $O_K(X^{0.55635})$.

For $1 \le n \le 10^{21}+1$, the power $2^n$ has only even digits exactly when
$n=1,2,3,6,11$. Finiteness without a restriction on the exponent remains open.

## What to check

| Result | Lean proof | Numerical calculation |
| --- | --- | --- |
| Theorems 1.1–1.2, counting and two blocks | `counting`, `two_blocks` | [Transfer bounds and Table 3](certificates/transfer_bounds.py) |
| Theorem 1.3, one block | `one_block` | None required |
| Theorem 1.4, explicit bounds | `explicit_bounds` | [Word counts](certificates/word_counts.cpp) and [weighted bounds](certificates/weighted_bounds.cpp) for the argument in Section 6 |
| Theorem 1.5, sparse exponents | `sparse_finiteness`, `through_twelve_of_check` | [Table 1](results/sparse/) |
| Theorem 1.6, bounded exponents | `bounded_of_empty` | [Table 2](results/bounded/) |

The [Lean statements](lean/Paper.lean) prove Theorems 1.1–1.4 and finiteness
at each fixed weight unconditionally. The exact list through weight 12 and
the bounded classification have explicit finite hypotheses. Lean proves
the deductions from those inputs. The search programs supply the numerical
results separately. See the [proof map](lean/PROOF_MAP.md) and
[Lean audit](results/lean_audit.txt).

## Quick checks

Run commands from the repository root. Python 3.9 or later and the standard
library suffice for the following checks.

```sh
make check
python3 certificates/transfer_bounds.py --small
```

The first command compares the saved runs, prints the counts in Tables 1
and 2, counts admissible words through length 12, verifies the four
displayed endings and checks the rational bounds in Section 6. The second regenerates the short certificate for the
exponent $0.55851$. Neither command runs an exponent search.

## Lean 4

Install Elan and a C toolchain. The [Lean project](lean/README.md) pins
Lean and Mathlib to v4.33.1.

```sh
make lean-cache
make lean
```

## Numerical certificates

The full transfer calculation uses integer and rational arithmetic.
The optional cross-check tests the translated lifts, Fourier coefficients
and the two depth-40 examples.

```sh
python3 certificates/transfer_bounds.py
python3 certificates/crosscheck.py
```

To build the numerical programs, use a 64-bit Linux system with GNU Make,
GCC, G++ with C++17, OpenMP and GMP including its C++ headers. The
depth-27 calculation uses about 3 GiB for its largest pair of arrays.
The depth-30 calculation uses 16 GiB for its two main arrays.

```sh
make build
build/word_counts 27 > build/words.txt
build/weighted_bounds 30 16 > build/vector.txt
python3 certificates/constants.py --words build/words.txt --vector build/vector.txt
```

Compare with the [saved certificate results](results/certificates/).
The printed decimal approximations are for display. The checks use the
integer ratios.

## Exponent searches

The programs use $m=n-1$. Doubling $2^m$ gives a power with all digits even
exactly when every digit of $2^m$ lies in $\{0,1,2,3,4\}$.
The reported list $m=0,1,2,5,10$ therefore gives $n=1,2,3,6,11$.

Run `make build` first. The following commands start independent calculations.

### Table 1

The two C++ programs count the nonzero base-5 digits of $\lfloor m/4\rfloor$.
The first uses residues modulo powers of 5 and the second uses decimal residues.
The Python reference evaluates each candidate separately through weight 7.

```sh
build/sparse 12
build/sparse_independent 12
python3 searches/crosschecks/sparse_reference.py 7
```

### Table 2

Each invocation takes one decimal cutoff. The four recorded runs used up to
20 OpenMP threads. The largest took about 2 hours 34 minutes.

```sh
export OMP_NUM_THREADS=20
build/bounded 1000000000000000
build/bounded 1000000000000000000
build/bounded 100000000000000000000
build/bounded 1000000000000000000000
```

The [largest run](results/bounded/bounded_1e21.txt) reached depth 70 and
reported zero survivors at depth 80. The direct check below 320 and the
empty final level together imply Theorem 1.6. Times and the choice among
tied deepest representatives can vary between runs.

The independent checks in Section 8 use decimal doubling, an affine
calculation and a second modular implementation.

```sh
python3 searches/crosschecks/direct.py 319
python3 searches/crosschecks/direct.py 1000000
build/affine 1000000
build/affine 1000000000000000000
build/modular 1000000000000000
```
