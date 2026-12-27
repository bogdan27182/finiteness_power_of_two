# Computational supplement

Run these commands from the directory containing this file. The paper states the inequalities, their error bounds and the inductions that propagate the finite tests to arbitrary lengths. The C programs compute the finite tests.

## Requirements

Use GCC with C11, 128-bit integer support, GNU Make, Bash, OpenMP, MPFR 4.2 or newer and GMP. Keep assertions enabled, use round-to-nearest IEEE arithmetic and disable contraction. The Makefile supplies the compiler options. Fast math and flush-to-zero modes are unsuitable.

The small checks need no special CPU instructions. The two programs `pair.c` and `check_last_cone.c` use AVX-512F and FMA. Large runs use x86-64 extended precision with at least 64 mantissa bits in long double. Allow at least 32 GiB of available memory for the moment calculations and 64 GiB for the largest slope calculations. Run the two large targets separately. Adjust `OMP_NUM_THREADS` to fit the machine.

## What to run

```sh
make quick
make moments
make slopes
```

* `make quick` runs the carry and mean comparisons, the single-digit Fourier tail test, the two-place interpolation check, the coefficient size check, the slope partition check and interval arithmetic for the final constants. It also checks the thresholds in the saved reports. A successful quick check alone does not reproduce the large computations.
* `make moments` recomputes the boundary integrals in Appendix A, the large lift comparisons in B, the continuous polynomial, mass and transform tests in C, and all three correlation tests in E. It checks the resulting files against the stated thresholds.
* `make slopes` recomputes the pointwise comparisons in Appendix D. This is the longest target. It runs both ordinary-digit sweeps, the refinements, the global weighted comparison and the slope-specific comparisons before checking the partition and exponent. The large convolutions can take many hours.

The last two targets use independent output files. The archive of reported values in `results/` is read-only from the perspective of these commands. Fresh executables go in `build/` and fresh outputs in `rerun/`. Run `make programs` to compile the entire suite without starting large computations. The individual commands, including grid sizes, slope residues and iteration counts, appear in `reproduce.sh` and the Makefile. Elapsed times and last-place roundoff can vary with hardware and reduction order.

## Inputs and proof map

The first line of `m6_mean.poly` gives the block length and number of nonnegative frequency indices. Each following line gives an index and its coefficient. Read the coefficients as the nearest binary64 values and extend to negative frequencies by symmetry. The search that selected this polynomial is unnecessary for verification. The file `refinements.txt` lists the 220 additional ordinary-digit residues of four times the slope modulo 5^8 and the number of iterations for each, in two columns.

| Location in the paper | Program | Report in `results/` |
| --- | --- | --- |
| A and B.1 | `check_subsqrt.c` | `check_subsqrt.out` |
| A and Section 3 | `cert_disc.c`, `check_steps.c` | `fine.out`, `check_steps.out` |
| B.1 | `certify_phi_zero.c` | `phi_zero.out` |
| B.2 | `pair.c` | `pair.out` |
| B.3 | `condition.c` | `phi_ten.out` |
| B.4 | `carry_wiener.c` | `carry_wiener.out` |
| C.2 and C.4 | `check_input.c`, `abs_moment.c` using `certify_sparse.c` | `check_input.out`, `abs35.out` |
| C.3 and C.4 | `spline.c` | `spline5.log` |
| D.1 | `check_kernel.c`, `check_last_cone.c` | `check_kernel.out`, `check_last_cone.out`, `sweep430.out`, `refinements.out` |
| D.2 and D.3 | `weighted_all.c`, `weighted_zero.c` | `exact.out`, `weighted_zero.out` |
| D.2 and D.3 | `weighted_one.c`, `weighted_fine.c` | `cert_q1_*.log`, `cert_q2_*.log` |
| D.4 | `verify_cover.c`, `check_five.c` | `verify_cover.out`, `check_five.out` |
| E.1, E.3 and E.4 | `digit_cert.c`, `mu_corr.c`, `phi_corr.c` | `digit_cert.out`, `mu_corr.out`, `phi_corr.out` |

For each row of a positive comparison the vector is a candidate. Only the maximum upper ratio over all states certifies a rate. Preliminary iterations labelled `warm1` or `fast(mid)` select the vectors. For the weighted refinements only the complete mesh comparisons labelled `CERT(ALL)` determine the reported bounds. The single-row direct checks are diagnostics.

The largest reported sixth root in the last slope class comes from residue 103192 in `cert_q2_E.log`. The final comparison uses 5.01223. In `mu_corr.out` the relevant vector has T = 256 and the reported comparison runs through iteration 10. The common-difference bounds use unnormalized correlations for the two discrete masses and probability averages for the lifted digit product.

To check only the reports after a fresh run, use `build/check_results rerun moments`, `build/check_results rerun slopes` and `build/verify_cover rerun`. The saved refinement report consolidates repeated tests of the same residue by taking the smallest guarded upper bound. Only orders and block sizes used in the paper are retained.
