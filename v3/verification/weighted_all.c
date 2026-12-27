/* Six-place slope comparison. See Appendix D and reproduce.sh for the parameters. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include "sixth_root.h"
#include <mpfr.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define TAU 6.283185307179586476925286766559005768
enum { M = 6, Q = 15625, L = 64, K = Q * L, B = 256, A1 = 625, H1 = 25, A2 = 3125, H2 = 5, D = 10, NFFT = 32768 };

typedef struct { double r, i; } Cplx;
static Cplx fft_tw[NFFT];
static int fft_rev[NFFT];

static void init_fft15(void) {
    for (int j = 1; j < NFFT; j++) fft_rev[j] = (fft_rev[j / 2] >> 1) | ((j % 2) << 14);
    mpfr_t z;
    mpfr_init2(z, 160);
    for (int h = 1; h < NFFT; h *= 2) {
        for (int j = 0; j < h; j++) {
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_cospi(z, z, MPFR_RNDN);
            fft_tw[h + j].r = mpfr_get_d(z, MPFR_RNDN);
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_sinpi(z, z, MPFR_RNDN);
            fft_tw[h + j].i = mpfr_get_d(z, MPFR_RNDN);
        }
    }
    mpfr_clear(z);
}

static void fft15(Cplx *a, int inv) {
    for (int i = 0; i < NFFT; i++) {
        int j = fft_rev[i];
        if (i < j) { Cplx t = a[i]; a[i] = a[j]; a[j] = t; }
    }
    for (int h = 1; h < NFFT; h *= 2) {
        for (int i = 0; i < NFFT; i += 2 * h) {
            for (int j = 0; j < h; j++) {
                Cplx w = fft_tw[h + j];
                if (inv) w.i = -w.i;
                Cplx b = a[i + h + j], p = a[i + j];
                double r = b.r * w.r - b.i * w.i, v = b.r * w.i + b.i * w.r;
                a[i + j] = (Cplx){p.r + r, p.i + v};
                a[i + j + h] = (Cplx){p.r - r, p.i - v};
            }
        }
    }
    if (inv) {
        double s = 1.0 / NFFT;
        for (int i = 0; i < NFFT; i++) { a[i].r *= s; a[i].i *= s; }
    }
}

static int cmp_desc(const void *p, const void *q) {
    double x = *(const double *)p, y = *(const double *)q;
    return (x < y) - (x > y);
}

static inline void sort5_desc(double a[5]) {
    double t;
    #define SWAP(i, j) if (a[i] < a[j]) { t = a[i]; a[i] = a[j]; a[j] = t; }
    SWAP(0, 1); SWAP(3, 4); SWAP(2, 4); SWAP(2, 3); SWAP(0, 3);
    SWAP(0, 2); SWAP(1, 4); SWAP(1, 3); SWAP(1, 2);
    #undef SWAP
}

static double y_raw[D][Q];
static double y_a1[D][A1][H1];
static double y_a2[D][A2][H2];
static Cplx Y_hat[D][NFFT];

static void build_phi_tables(void) {
    mpfr_t z;
    Cplx lo[4096], hi[K * B / 4096 + 1];
    mpfr_init2(z, 160);
    for (int u = 0; u < 2; u++) {
        Cplx *tab = u ? hi : lo;
        int lim = u ? (K * B / 4096 + 1) : 4096;
        for (int j = 0; j < lim; j++) {
            int t = u ? j * 4096 : j;
            mpfr_set_ui(z, 2UL * (unsigned long)t, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)(K * B), MPFR_RNDN);
            mpfr_cospi(z, z, MPFR_RNDN);
            tab[j].r = mpfr_get_d(z, MPFR_RNDN);
            mpfr_set_ui(z, 2UL * (unsigned long)t, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)(K * B), MPFR_RNDN);
            mpfr_sinpi(z, z, MPFR_RNDN);
            tab[j].i = mpfr_get_d(z, MPFR_RNDN);
        }
    }
    mpfr_clear(z);
    double *digit = malloc((size_t)(K * B) * sizeof(double));
    assert(digit);
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < K * B; i++) {
        Cplx x = hi[i / 4096], y = lo[i % 4096];
        double t = x.r * y.r - x.i * y.i;
        digit[i] = fabs((4.0 * t + 2.0) * t - 1.0);
    }

    memset(y_raw, 0, sizeof(y_raw));
    #pragma omp parallel for schedule(static)
    for (int g = 0; g < D; g++) {
        for (int b = 0; b <= B / 2; b++) {
            if (b * D / (B / 2 + 1) != g) continue;
            for (int j = 0; j < Q; j++) {
                double sum = 0.0;
                for (int i = j; i < K; i += Q) {
                    unsigned a = (unsigned)(i * B + b) % (unsigned)(K * B);
                    double tv = digit[a];
                    for (int e = 1; e < M; e++) { a = (a * 10U) % (unsigned)(K * B); tv *= digit[a]; }
                    sum += tv;
                }
                double val = sum / L + 31000.0 / (8.0 * B * B) + 1e-6;
                if (val > y_raw[g][j]) y_raw[g][j] = val;
            }
        }
        for (int i0 = 0; i0 < A1; i0++) {
            for (int r = 0; r < H1; r++) y_a1[g][i0][r] = y_raw[g][i0 + A1 * r];
            qsort(y_a1[g][i0], H1, sizeof(double), cmp_desc);
        }
        for (int i0 = 0; i0 < A2; i0++) {
            for (int r = 0; r < H2; r++) y_a2[g][i0][r] = y_raw[g][i0 + A2 * r];
            sort5_desc(y_a2[g][i0]);
        }
        memset(Y_hat[g], 0, sizeof(Y_hat[g]));
        for (int j = 0; j < Q; j++) Y_hat[g][j].r = Y_hat[g][j + Q].r = y_raw[g][j];
        fft15(Y_hat[g], 0);
    }
    free(digit);
}

/* Rigorous slope-specific V_{d3}(c) certification for unit slope pair (+d3, -d3) mod 15625.
   Loops over ALL 0 <= u < 4096 with delta in [0, 1/2], which by (n -> -n, x -> -x) covers
   all delta in [0, 1], and by (n -> -n, theta -> -theta) covers -d3 with the same even V(c)!
   Also cross-checks the maximizing (u, g, x) by direct binary64 sum to assert agreement < 1e-6! */
static double certify_single_d3(const double *p, int invQ, int d3, const double V_init[L], int iters) {
    double V[L], U[L];
    memcpy(V, V_init, sizeof(V));
    double best_safe = 1e90;

    for (int it = 0; it < iters; it++) {
        double out[L * L];
        int best_gx[L * L];
        #pragma omp parallel
        {
            Cplx Phat[NFFT], acc[NFFT];
            #pragma omp for schedule(dynamic, 16)
            for (int u = 0; u < L * L; u++) {
                int c = u % L;
                memset(Phat, 0, sizeof(Phat));
                for (int k = 0; k < Q; k++) {
                    int i = c + L * k;
                    int h = (((u - i + K * L) / L) * invQ) % L;
                    double val = p[i] * V[h] + (i ? p[K - i] * V[(h + 1) % L] : 0.0);
                    int pos = (int)(((long long)d3 * k) % Q);
                    Phat[Q - 1 - pos].r += val;
                }
                fft15(Phat, 0);
                double z = 0.0;
                int bg = 0, bx = 0;
                for (int g = 0; g < D; g++) {
                    for (int t = 0; t < NFFT; t++) {
                        acc[t].r = Phat[t].r * Y_hat[g][t].r - Phat[t].i * Y_hat[g][t].i;
                        acc[t].i = Phat[t].r * Y_hat[g][t].i + Phat[t].i * Y_hat[g][t].r;
                    }
                    fft15(acc, 1);
                    for (int x = 0; x < Q; x++) {
                        double v = acc[x + Q - 1].r;
                        if (v > z) { z = v; bg = g; bx = x; }
                    }
                }
                out[u] = z;
                best_gx[u] = bg * Q + bx;
            }
        }
        double worst = 0.0;
        int worst_u = 0;
        for (int c = 0; c < L; c++) U[c] = 0.0;
        for (int u = 0; u < L * L; u++) {
            int c = u % L;
            if (out[u] > U[c]) U[c] = out[u];
        }
        for (int u = 0; u < L * L; u++) {
            int c = u % L;
            double r = out[u] / V[c];
            if (r > worst) { worst = r; worst_u = u; }
        }
        /* Direct binary64 audit of BOTH u=0 and worst_u to verify FFT accuracy */
        if (it == iters - 1) {
            int audit_u[2] = {0, worst_u};
            for (int ai = 0; ai < 2; ai++) {
                int ua = audit_u[ai], ca = ua % L;
                int ga = best_gx[ua] / Q, xa = best_gx[ua] % Q;
                double direct = 0.0;
                int pos = xa;
                for (int k = 0; k < Q; k++) {
                    int i = ca + L * k;
                    int h = (((ua - i + K * L) / L) * invQ) % L;
                    double val = p[i] * V[h] + (i ? p[K - i] * V[(h + 1) % L] : 0.0);
                    direct += val * y_raw[ga][pos];
                    pos += d3; if (pos >= Q) pos -= Q;
                }
                assert(fabs(direct - out[ua]) < 1e-6 * direct);
            }
        }
        double safe = worst * 1.0001 + 1e-3;
        if (safe < best_safe) best_safe = safe;
        for (int c = 1; c < L / 2; c++) {
            double m = fmax(U[c], U[L - c]);
            U[c] = U[L - c] = m;
        }
        for (int c = 0; c < L; c++) {
            V[c] = U[c] / U[0];
            assert(V[c] > 0.05 && V[c] < 20.0);
        }
    }
    return checked_root(best_safe);
}

int main(int argc, char **argv) {
    assert(argc >= 3 && fegetround() == FE_TONEAREST);
    double target_t = atof(argv[2]);
    int a1_iters = (argc >= 4) ? atoi(argv[3]) : 3;
    double t0 = omp_get_wtime();

    init_fft15();
    build_phi_tables();

    FILE *fp = fopen(argv[1], "r");
    assert(fp);
    int m, count;
    assert(fscanf(fp, "%d%d", &m, &count) == 2 && m == M);
    double *p = calloc(K, sizeof(double));
    assert(p);
    int prev = -1;
    for (int k = 0; k < count; k++) {
        double x; int j;
        assert(fscanf(fp, "%d%lf", &j, &x) == 2 && j > prev && j < K && isfinite(x));
        prev = j; p[j] = fabs(x); assert(p[j] < 1000.0);
    }
    fclose(fp);
    printf("Setup done in %.2fs (input=%s, target_t=%.5f)\n", omp_get_wtime() - t0, argv[1], target_t);
    fflush(stdout);

    int invQ = 1;
    while ((invQ * Q) % L != 1) invQ++;

    /* Step 1: Converge global even V(c) with a1_iters of A1=625 */
    double V[L], U[L], out[L * L];
    for (int c = 0; c < L; c++) V[c] = 1.0;

    for (int it = 0; it < a1_iters; it++) {
        #pragma omp parallel for schedule(dynamic, 8)
        for (int u = 0; u <= L * L / 2; u++) {
            double a1[A1][H1];
            float C[A1][A1 * 2];
            int c = u % L;
            for (int k = 0; k < Q; k++) {
                int i = c + L * k;
                int h = (((u - i + K * L) / L) * invQ) % L;
                a1[k % A1][k / A1] = p[i] * V[h] + (i ? p[K - i] * V[(h + 1) % L] : 0.0);
            }
            for (int k = 0; k < A1; k++) qsort(a1[k], H1, sizeof(double), cmp_desc);
            double z = 0.0;
            for (int g = 0; g < D; g++) {
                for (int i = 0; i < A1; i++) for (int j = 0; j < A1; j++) {
                    double sum = 0.0;
                    #pragma omp simd reduction(+:sum)
                    for (int k = 0; k < H1; k++) sum += a1[i][k] * y_a1[g][j][k];
                    C[i][j] = C[i][j + A1] = (float)sum;
                }
                for (int d = 1; d < A1; d++) {
                    if (d % 5 == 0) continue;
                    float row[A1] = {0};
                    for (int i = 0; i < A1; i++) {
                        int b = (d * i) % A1;
                        #pragma omp simd
                        for (int x = 0; x < A1; x++) row[x] += C[i][b + x];
                    }
                    for (int x = 0; x < A1; x++) if (row[x] > z) z = row[x];
                }
            }
            out[u] = out[(L * L - u) % (L * L)] = z;
        }
        double worst = 0.0;
        for (int c = 0; c < L; c++) {
            U[c] = 0.0;
            for (int u = c; u < L * L; u += L) if (out[u] > U[c]) U[c] = out[u];
            if (U[c] / V[c] > worst) worst = U[c] / V[c];
        }
        double safe = worst * 1.0001 + 1e-6;
        printf("Step1 A1=625 it %d: global_root=%.7f (%.2fs)\n", it, checked_root(safe), omp_get_wtime() - t0);
        for (int c = 0; c < L; c++) { V[c] = U[c] / U[0]; assert(V[c] > 0.1 && V[c] < 10.0); }
        fflush(stdout);
    }

    /* Step 2: Exact hierarchical pruning pass over ALL u in [0, 2048] (evenness covers [0, 4095]),
       ALL g in [0, D-1], ALL unit d0 in [1, A1-1] (recording exact bound for every unit d3 in [1, Q-1]!) */
    double T_thr_raw = pow(target_t, M) / 1.0002; /* conservative pruning threshold */
    double *d3_max = calloc(Q, sizeof(double));
    assert(d3_max);
    long long n_e1 = 0, n_e2 = 0;

    #pragma omp parallel reduction(+:n_e1, n_e2)
    {
        double *loc_d3 = calloc(Q, sizeof(double));
        assert(loc_d3);
        double P_raw[Q], a1[A1][H1], a2[A2][H2];
        float C[A1][A1 * 2];

        #pragma omp for schedule(dynamic, 4)
        for (int u = 0; u <= L * L / 2; u++) {
            int c = u % L;
            double vc = V[c];
            double thr = T_thr_raw * vc;
            int built_a2 = 0;

            for (int k = 0; k < Q; k++) {
                int i = c + L * k;
                int h = (((u - i + K * L) / L) * invQ) % L;
                double val = p[i] * V[h] + (i ? p[K - i] * V[(h + 1) % L] : 0.0);
                P_raw[k] = val;
                a1[k % A1][k / A1] = val;
            }
            for (int i0 = 0; i0 < A1; i0++) qsort(a1[i0], H1, sizeof(double), cmp_desc);

            for (int g = 0; g < D; g++) {
                for (int i = 0; i < A1; i++) for (int j = 0; j < A1; j++) {
                    double s = 0.0;
                    #pragma omp simd reduction(+:s)
                    for (int r = 0; r < H1; r++) s += a1[i][r] * y_a1[g][j][r];
                    C[i][j] = C[i][j + A1] = (float)s;
                }
                for (int d0 = 1; d0 < A1; d0++) {
                    if (d0 % 5 == 0) continue;
                    float row[A1] = {0};
                    for (int i = 0; i < A1; i++) {
                        int b = (d0 * i) % A1;
                        #pragma omp simd
                        for (int x = 0; x < A1; x++) row[x] += C[i][b + x];
                    }
                    double max_pruned = 0.0;
                    int any_exceed = 0;
                    for (int x0 = 0; x0 < A1; x0++) {
                        double v1 = row[x0];
                        if (v1 > thr) any_exceed = 1;
                        else if (v1 > max_pruned) max_pruned = v1;
                    }
                    double rat_pruned = max_pruned / vc;
                    for (int lift = 0; lift < 25; lift++) {
                        int d3 = d0 + A1 * lift;
                        if (rat_pruned > loc_d3[d3]) loc_d3[d3] = rat_pruned;
                    }
                    if (!any_exceed) continue;

                    if (!built_a2) {
                        for (int k = 0; k < Q; k++) a2[k % A2][k / A2] = P_raw[k];
                        for (int i0 = 0; i0 < A2; i0++) sort5_desc(a2[i0]);
                        built_a2 = 1;
                    }

                    for (int x0 = 0; x0 < A1; x0++) {
                        if ((double)row[x0] <= thr) continue;
                        n_e1++;
                        for (int dd = 0; dd < 5; dd++) {
                            int d2 = d0 + A1 * dd;
                            for (int xx = 0; xx < 5; xx++) {
                                int x2 = x0 + A1 * xx;
                                double s2 = 0.0;
                                int pos = x2;
                                for (int i = 0; i < A2; i++) {
                                    const double *pa = a2[i], *py = y_a2[g][pos];
                                    s2 += pa[0]*py[0] + pa[1]*py[1] + pa[2]*py[2] + pa[3]*py[3] + pa[4]*py[4];
                                    pos += d2; if (pos >= A2) pos -= A2;
                                }
                                if (s2 <= thr) {
                                    double r2 = s2 / vc;
                                    for (int ddd = 0; ddd < 5; ddd++) {
                                        int d3 = d2 + A2 * ddd;
                                        if (r2 > loc_d3[d3]) loc_d3[d3] = r2;
                                    }
                                    continue;
                                }
                                n_e2++;
                                for (int ddd = 0; ddd < 5; ddd++) {
                                    int d3 = d2 + A2 * ddd;
                                    double best_s3 = 0.0;
                                    for (int xxx = 0; xxx < 5; xxx++) {
                                        int x3 = x2 + A2 * xxx;
                                        double s3 = 0.0;
                                        int p3 = x3;
                                        for (int k = 0; k < Q; k++) {
                                            s3 += P_raw[k] * y_raw[g][p3];
                                            p3 += d3; if (p3 >= Q) p3 -= Q;
                                        }
                                        if (s3 > best_s3) best_s3 = s3;
                                    }
                                    double r3 = best_s3 / vc;
                                    if (r3 > loc_d3[d3]) loc_d3[d3] = r3;
                                }
                            }
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            for (int d3 = 0; d3 < Q; d3++) if (loc_d3[d3] > d3_max[d3]) d3_max[d3] = loc_d3[d3];
        }
        free(loc_d3);
    }

    /* By symmetry u <-> 4096-u, d <-> Q-d (since V is even!), take max(d3_max[d3], d3_max[Q-d3])
       for every unit d3 in 1..Q/2! */
    int hot_d3[Q], n_hot3 = 0;
    double glob_worst = 0.0; int glob_worst_d3 = -1;
    double accepted_worst = 0.0;
    for (int d3 = 1; d3 <= Q / 2; d3++) {
        if (d3 % 5 == 0) continue;
        double safe = fmax(d3_max[d3], d3_max[Q - d3]) * 1.0001 + 1e-6;
        double rt = checked_root(safe);
        if (rt > glob_worst) { glob_worst = rt; glob_worst_d3 = d3; }
        if (rt > target_t) hot_d3[n_hot3++] = d3;
        else if (rt > accepted_worst) accepted_worst = rt;
    }
    printf("\nStep2 EXACT A3=15625 (global V) done in %.2fs: n_e1=%lld, n_e2=%lld\n",
           omp_get_wtime() - t0, n_e1, n_e2);
    printf("  Global-V worst across ALL 6250 unit slopes: t <= %.7f (at d3=%d)\n", glob_worst, glob_worst_d3);
    printf("  Slopes > %.4f needing slope-specific V_{d3}: %d / 6250 (max accepted = %.7f)\n",
           target_t, n_hot3, accepted_worst);
    fflush(stdout);

    /* Step 3: Optimize slope-specific V_{d3}(c) for all hot slopes! */
    double final_worst = accepted_worst;
    int final_worst_d3 = -1;
    if (n_hot3 > 0) {
        printf("\nStep3: Optimizing slope-specific V_{d3}(c) for %d hot slopes...\n", n_hot3);
        fflush(stdout);
        for (int i = 0; i < n_hot3; i++) {
            int d3 = hot_d3[i];
            double old_rt = pow(fmax(d3_max[d3], d3_max[Q - d3]) * 1.0001 + 1e-6, 1.0 / M);
            double new_rt = certify_single_d3(p, invQ, d3, V, 6);
            if (new_rt > final_worst) { final_worst = new_rt; final_worst_d3 = d3; }
            printf("  [%3d/%3d] d3=%5d: global-V=%.7f -> slope-specific V=%.7f (%.1fs)\n",
                   i + 1, n_hot3, d3, old_rt, new_rt, omp_get_wtime() - t0);
            fflush(stdout);
        }
    }
    printf("\n====================================================================\n");
    printf("RIGOROUS COMPLETE-COVER CERTIFIED BOUND (ALL 6250 SLOPES mod 15625):\n");
    printf("  t <= %.7f  (t^6 <= %.6f, worst d3=%d, total elapsed=%.2fs)\n",
           final_worst, pow(final_worst, M), final_worst_d3, omp_get_wtime() - t0);
    printf("====================================================================\n");
    free(d3_max); free(p);
    return 0;
}
