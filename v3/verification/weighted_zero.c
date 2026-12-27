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

enum { M = 6, Q = 15625, L = 64, K = Q * L, B = 256, D = 10, NFFT = 32768 };

typedef struct { double r, i; } Cplx;
static Cplx fft_tw[NFFT];
static int fft_rev[NFFT];
static double y_raw[D][Q];
static Cplx Y_hat[D][NFFT];

static void init_fft15(void) {
    for (int j = 1; j < NFFT; j++) fft_rev[j] = (fft_rev[j / 2] >> 1) | ((j % 2) << 14);
    mpfr_t z; mpfr_init2(z, 160);
    for (int h = 1; h < NFFT; h *= 2) {
        for (int j = 0; j < h; j++) {
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_cospi(z, z, MPFR_RNDN); fft_tw[h + j].r = mpfr_get_d(z, MPFR_RNDN);
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_sinpi(z, z, MPFR_RNDN); fft_tw[h + j].i = mpfr_get_d(z, MPFR_RNDN);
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
            mpfr_cospi(z, z, MPFR_RNDN); tab[j].r = mpfr_get_d(z, MPFR_RNDN);
            mpfr_set_ui(z, 2UL * (unsigned long)t, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)(K * B), MPFR_RNDN);
            mpfr_sinpi(z, z, MPFR_RNDN); tab[j].i = mpfr_get_d(z, MPFR_RNDN);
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
        memset(Y_hat[g], 0, sizeof(Y_hat[g]));
        for (int j = 0; j < Q; j++) Y_hat[g][j].r = Y_hat[g][j + Q].r = y_raw[g][j];
        fft15(Y_hat[g], 0);
    }
    free(digit);
}

static double certify_single_d3(const double *p, int invQ, int d3, int iters) {
    double V[L], U[L];
    for (int c = 0; c < L; c++) V[c] = 1.0;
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
                double z = 0.0; int bg = 0, bx = 0;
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
                out[u] = z; best_gx[u] = bg * Q + bx;
            }
        }
        double worst = 0.0; int worst_u = 0;
        for (int c = 0; c < L; c++) U[c] = 0.0;
        for (int u = 0; u < L * L; u++) {
            int c = u % L;
            if (out[u] > U[c]) U[c] = out[u];
            double r = out[u] / V[c];
            if (r > worst) { worst = r; worst_u = u; }
        }
        if (it == iters - 1) {
            int audit_u[2] = {0, worst_u};
            for (int ai = 0; ai < 2; ai++) {
                int ua = audit_u[ai], ca = ua % L;
                int ga = best_gx[ua] / Q, xa = best_gx[ua] % Q;
                double direct = 0.0; int pos = xa;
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
        for (int c = 1; c < L / 2; c++) { double m = fmax(U[c], U[L - c]); U[c] = U[L - c] = m; }
        for (int c = 0; c < L; c++) { V[c] = U[c] / U[0]; assert(V[c] > 0.05 && V[c] < 20.0); }
    }
    return checked_root(best_safe);
}

int main(int argc, char **argv) {
    assert(argc >= 3 && fegetround() == FE_TONEAREST);
    init_fft15();
    build_phi_tables();
    FILE *fp = fopen(argv[1], "r"); assert(fp);
    int m, count; assert(fscanf(fp, "%d%d", &m, &count) == 2 && m == M);
    double *p = calloc(K, sizeof(double)); assert(p);
    for (int k = 0; k < count; k++) {
        int j; double x; assert(fscanf(fp, "%d%lf", &j, &x) == 2);
        p[j] = fabs(x);
    }
    fclose(fp);
    int invQ = 1; while ((invQ * Q) % L != 1) invQ++;
    for (int i = 2; i < argc; i++) {
        int d3 = atoi(argv[i]);
        double t0 = omp_get_wtime();
        double rt = certify_single_d3(p, invQ, d3, 8);
        printf("CERTIFIED q=0 d3=%5d: t <= %.7f (T^6 <= %.4f) [%.2fs]\n",
               d3, rt, pow(rt, M), omp_get_wtime() - t0);
        fflush(stdout);
    }
    free(p);
    return 0;
}
