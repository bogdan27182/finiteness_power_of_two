/* Six-place slope comparison. See Appendix D and reproduce.sh for the parameters. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include "sixth_root.h"
#include <mpfr.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { M = 6, Q = 15625, L = 64, K = Q * L, B = 256, BMAX = 129 };

typedef struct { double r, i; } Cplx;

/* Radix-4 FFT plan (n = 4^stages, e.g. 2^18 = 4^9 or 2^20 = 4^10) with 160-bit MPFR twiddles */
typedef struct {
    int n, stages;
    int *rev;
    Cplx *tw1, *tw2, *tw3; /* indexed by offset[s] + j */
    int off[16];
} R4Plan;

static void r4_init_mpfr(R4Plan *P, int bits) {
    assert(bits % 2 == 0 && bits >= 2 && bits <= 22);
    P->stages = bits / 2;
    P->n = 1 << bits;
    P->rev = calloc(P->n, sizeof(int));
    assert(P->rev);
    for (int i = 0; i < P->n; i++) {
        int x = i, r = 0;
        for (int s = 0; s < P->stages; s++) {
            r = (r << 2) | (x & 3);
            x >>= 2;
        }
        P->rev[i] = r;
    }
    int tot = 0;
    for (int s = 0, h = 1; s < P->stages; s++, h <<= 2) {
        P->off[s] = tot;
        tot += h;
    }
    P->tw1 = calloc(tot, sizeof(Cplx));
    P->tw2 = calloc(tot, sizeof(Cplx));
    P->tw3 = calloc(tot, sizeof(Cplx));
    assert(P->tw1 && P->tw2 && P->tw3);
    mpfr_t z;
    mpfr_init2(z, 160);
    for (int s = 0, h = 1; s < P->stages; s++, h <<= 2) {
        int o = P->off[s];
        unsigned long den = 2UL * (unsigned long)h; /* angle = 2*pi*m*j / (4h) = pi * (m*j) / (2h) */
        for (int j = 0; j < h; j++) {
            for (int m = 1; m <= 3; m++) {
                mpfr_set_ui(z, (unsigned long)m * (unsigned long)j, MPFR_RNDN);
                mpfr_div_ui(z, z, den, MPFR_RNDN);
                double cr = (mpfr_cospi(z, z, MPFR_RNDN), mpfr_get_d(z, MPFR_RNDN));
                mpfr_set_ui(z, (unsigned long)m * (unsigned long)j, MPFR_RNDN);
                mpfr_div_ui(z, z, den, MPFR_RNDN);
                double sr = (mpfr_sinpi(z, z, MPFR_RNDN), mpfr_get_d(z, MPFR_RNDN));
                if (m == 1) P->tw1[o + j] = (Cplx){cr, sr};
                else if (m == 2) P->tw2[o + j] = (Cplx){cr, sr};
                else P->tw3[o + j] = (Cplx){cr, sr};
            }
        }
    }
    mpfr_clear(z);
}

static void r4_free(R4Plan *P) {
    free(P->rev); free(P->tw1); free(P->tw2); free(P->tw3);
}

static inline void r4_exec(const R4Plan *P, Cplx *a, int inv) {
    int n = P->n;
    const int *rev = P->rev;
    for (int i = 0; i < n; i++) {
        int j = rev[i];
        if (i < j) { Cplx tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
    }
    /* Stage 0 (h = 1, all twiddles = 1) */
    if (!inv) {
        for (int i = 0; i < n; i += 4) {
            Cplx x0 = a[i], x1 = a[i + 1], x2 = a[i + 2], x3 = a[i + 3];
            double a0r = x0.r + x2.r, a0i = x0.i + x2.i;
            double a1r = x0.r - x2.r, a1i = x0.i - x2.i;
            double b0r = x1.r + x3.r, b0i = x1.i + x3.i;
            double b1r = x1.r - x3.r, b1i = x1.i - x3.i;
            a[i]     = (Cplx){a0r + b0r, a0i + b0i};
            a[i + 1] = (Cplx){a1r - b1i, a1i + b1r};
            a[i + 2] = (Cplx){a0r - b0r, a0i - b0i};
            a[i + 3] = (Cplx){a1r + b1i, a1i - b1r};
        }
    } else {
        for (int i = 0; i < n; i += 4) {
            Cplx x0 = a[i], x1 = a[i + 1], x2 = a[i + 2], x3 = a[i + 3];
            double a0r = x0.r + x2.r, a0i = x0.i + x2.i;
            double a1r = x0.r - x2.r, a1i = x0.i - x2.i;
            double b0r = x1.r + x3.r, b0i = x1.i + x3.i;
            double b1r = x1.r - x3.r, b1i = x1.i - x3.i;
            a[i]     = (Cplx){a0r + b0r, a0i + b0i};
            a[i + 1] = (Cplx){a1r + b1i, a1i - b1r};
            a[i + 2] = (Cplx){a0r - b0r, a0i - b0i};
            a[i + 3] = (Cplx){a1r - b1i, a1i + b1r};
        }
    }
    for (int s = 1, h = 4; s < P->stages; s++, h <<= 2) {
        int step = h << 2;
        const Cplx *w1 = P->tw1 + P->off[s];
        const Cplx *w2 = P->tw2 + P->off[s];
        const Cplx *w3 = P->tw3 + P->off[s];
        if (!inv) {
            for (int i = 0; i < n; i += step) {
                Cplx *p0 = a + i, *p1 = p0 + h, *p2 = p1 + h, *p3 = p2 + h;
                for (int j = 0; j < h; j++) {
                    Cplx x0 = p0[j], x1 = p1[j], x2 = p2[j], x3 = p3[j];
                    Cplx u1 = w1[j], u2 = w2[j], u3 = w3[j];
                    double t1r = x1.r * u1.r - x1.i * u1.i, t1i = x1.r * u1.i + x1.i * u1.r;
                    double t2r = x2.r * u2.r - x2.i * u2.i, t2i = x2.r * u2.i + x2.i * u2.r;
                    double t3r = x3.r * u3.r - x3.i * u3.i, t3i = x3.r * u3.i + x3.i * u3.r;
                    double a0r = x0.r + t2r, a0i = x0.i + t2i;
                    double a1r = x0.r - t2r, a1i = x0.i - t2i;
                    double b0r = t1r + t3r,  b0i = t1i + t3i;
                    double b1r = t1r - t3r,  b1i = t1i - t3i;
                    p0[j] = (Cplx){a0r + b0r, a0i + b0i};
                    p1[j] = (Cplx){a1r - b1i, a1i + b1r};
                    p2[j] = (Cplx){a0r - b0r, a0i - b0i};
                    p3[j] = (Cplx){a1r + b1i, a1i - b1r};
                }
            }
        } else {
            for (int i = 0; i < n; i += step) {
                Cplx *p0 = a + i, *p1 = p0 + h, *p2 = p1 + h, *p3 = p2 + h;
                for (int j = 0; j < h; j++) {
                    Cplx x0 = p0[j], x1 = p1[j], x2 = p2[j], x3 = p3[j];
                    Cplx u1 = w1[j], u2 = w2[j], u3 = w3[j];
                    double t1r = x1.r * u1.r + x1.i * u1.i, t1i = x1.i * u1.r - x1.r * u1.i;
                    double t2r = x2.r * u2.r + x2.i * u2.i, t2i = x2.i * u2.r - x2.r * u2.i;
                    double t3r = x3.r * u3.r + x3.i * u3.i, t3i = x3.i * u3.r - x3.r * u3.i;
                    double a0r = x0.r + t2r, a0i = x0.i + t2i;
                    double a1r = x0.r - t2r, a1i = x0.i - t2i;
                    double b0r = t1r + t3r,  b0i = t1i + t3i;
                    double b1r = t1r - t3r,  b1i = t1i - t3i;
                    p0[j] = (Cplx){a0r + b0r, a0i + b0i};
                    p1[j] = (Cplx){a1r + b1i, a1i - b1r};
                    p2[j] = (Cplx){a0r - b0r, a0i - b0i};
                    p3[j] = (Cplx){a1r - b1i, a1i + b1r};
                }
            }
        }
    }
    if (inv) {
        double s = 1.0 / (double)n;
        for (int i = 0; i < n; i++) { a[i].r *= s; a[i].i *= s; }
    }
}

/* Unpack FFT(A + i*B) into separate spectra outA, outB (length n) */
static inline void unpack_two_real(const Cplx *z, Cplx *outA, Cplx *outB, int n) {
    outA[0] = (Cplx){z[0].r, 0.0};
    outB[0] = (Cplx){z[0].i, 0.0};
    int half = n >> 1;
    outA[half] = (Cplx){z[half].r, 0.0};
    outB[half] = (Cplx){z[half].i, 0.0};
    for (int k = 1; k < half; k++) {
        Cplx zk = z[k], zm = z[n - k];
        Cplx a = {0.5 * (zk.r + zm.r), 0.5 * (zk.i - zm.i)};
        Cplx b = {0.5 * (zk.i + zm.i), 0.5 * (zm.r - zk.r)};
        outA[k] = a;
        outA[n - k] = (Cplx){a.r, -a.i};
        outB[k] = b;
        outB[n - k] = (Cplx){b.r, -b.i};
    }
}

static double *F6_grid;

static void build_F6_grid(void) {
    mpfr_t z; mpfr_init2(z, 160);
    int KB = K * B;
    Cplx lo[4096];
    Cplx *hi = malloc((size_t)(KB / 4096 + 2) * sizeof(Cplx));
    assert(hi);
    for (int j = 0; j < 4096; j++) {
        mpfr_set_ui(z, 2UL * j, MPFR_RNDN); mpfr_div_ui(z, z, (unsigned long)KB, MPFR_RNDN);
        mpfr_cospi(z, z, MPFR_RNDN); lo[j].r = mpfr_get_d(z, MPFR_RNDN);
        mpfr_set_ui(z, 2UL * j, MPFR_RNDN); mpfr_div_ui(z, z, (unsigned long)KB, MPFR_RNDN);
        mpfr_sinpi(z, z, MPFR_RNDN); lo[j].i = mpfr_get_d(z, MPFR_RNDN);
    }
    for (int j = 0; j <= KB / 4096 + 1; j++) {
        mpfr_set_ui(z, 2UL * 4096UL * j, MPFR_RNDN); mpfr_div_ui(z, z, (unsigned long)KB, MPFR_RNDN);
        mpfr_cospi(z, z, MPFR_RNDN); hi[j].r = mpfr_get_d(z, MPFR_RNDN);
        mpfr_set_ui(z, 2UL * 4096UL * j, MPFR_RNDN); mpfr_div_ui(z, z, (unsigned long)KB, MPFR_RNDN);
        mpfr_sinpi(z, z, MPFR_RNDN); hi[j].i = mpfr_get_d(z, MPFR_RNDN);
    }
    mpfr_clear(z);

    double *dig = malloc((size_t)KB * sizeof(double));
    assert(dig);
    #pragma omp parallel for schedule(static)
    for (int i = 0; i < KB; i++) {
        Cplx x = hi[i / 4096], y = lo[i % 4096];
        double t = x.r * y.r - x.i * y.i;
        dig[i] = fabs((4.0 * t + 2.0) * t - 1.0);
    }
    free(hi);

    F6_grid = malloc((size_t)(BMAX + 1) * K * sizeof(double));
    assert(F6_grid);
    #pragma omp parallel for schedule(static)
    for (int b = 0; b <= BMAX; b++) {
        double *dst = F6_grid + (size_t)b * K;
        for (int a0 = 0; a0 < Q; a0++) {
            for (int v = 0; v < L; v++) {
                int i = a0 + Q * v;
                unsigned idx = (unsigned)((uint64_t)i * B + (uint64_t)b) % (unsigned)KB;
                double tv = dig[idx];
                for (int e = 1; e < M; e++) { idx = (idx * 10U) % (unsigned)KB; tv *= dig[idx]; }
                dst[(size_t)a0 * L + v] = tv / L;
            }
        }
    }
    free(dig);
}

/* Indexing for V[c][a][bin]: c in 0..63, a in 0..P5-1, bin in 0..NBIN-1 */
static inline int v_idx(int c, int a, int b, int P5, int NBIN) {
    return (c * P5 + a) * NBIN + b;
}

static inline int sym_a(int c, int a, int d_mod, int P5) {
    if (c == 0) return (P5 - a) % P5;
    return (((P5 - a) + d_mod) % P5 + P5) % P5;
}

static void reflect_V_from_pos(double *V, int d_mod, int P5, int D_cert) {
    int NBIN = 2 * D_cert;
    for (int c = 0; c < L; c++) {
        int cp = (L - c) & 63;
        for (int a = 0; a < P5; a++) {
            int ap = sym_a(c, a, d_mod, P5);
            for (int g = 0; g < D_cert; g++)
                V[v_idx(cp, ap, D_cert - 1 - g, P5, NBIN)] = V[v_idx(c, a, D_cert + g, P5, NBIN)];
        }
    }
    for (int c = 0; c < L; c++) {
        int cp = (L - c) & 63;
        for (int a = 0; a < P5; a++) {
            int ap = sym_a(c, a, d_mod, P5);
            for (int b = 0; b < NBIN; b++)
                assert(V[v_idx(c, a, b, P5, NBIN)] == V[v_idx(cp, ap, NBIN - 1 - b, P5, NBIN)]);
        }
    }
}

/* Exact child bin for v in 0..63, D_cert in {1, 4, 8} */
static inline int child_bin(int v, int D_cert) {
    int shift = (D_cert == 8) ? 2 : (D_cert == 4 ? 3 : 5);
    return (v < 32) ? (D_cert + (v >> shift)) : ((v - 32) >> shift);
}
static inline int is_dip_v(int v, int D_cert) {
    int mask = (D_cert == 8) ? 3 : (D_cert == 4 ? 7 : 31);
    return ((v & mask) == 0 && v != 32);
}
static inline int bin_blo(int g, int D_cert) { return (128 / D_cert) * g; }
static inline int bin_bhi(int g, int D_cert) { return (g == D_cert - 1) ? BMAX : ((128 / D_cert) * (g + 1)); }

static double audit_direct(const double *p, const double *V,
                           int P5, int NMOD, int D_cert,
                           int64_t theta, int d_mod, int invQ64, int invL_P5,
                           int c, int beta, int g, int fast_mode, int X) {
    int NBIN = 2 * D_cert;
    int step = 128 / D_cert;
    int blo = fast_mode ? (step * g + step / 2) : bin_blo(g, D_cert);
    int bhi = fast_mode ? (step * g + step / 2) : bin_bhi(g, D_cert);
    double pad = fast_mode ? 0.0 : ((31000.0 / (8.0 * B * B) + 1e-6) / L);
    double tot = 0.0;
    for (int k = 0; k < Q; k++) {
        int i = c + L * k;
        int h = (((beta - (k & 63) + 2 * L) * invQ64) & 63);
        int c_neg = (h + 1) & 63;
        int z = (int)((X + (int64_t)d_mod * k) % NMOD);
        int a0 = z % Q, qz = z / Q;
        int th_pos = (int)((theta * h) % P5);
        int th_neg = (int)(((theta * c_neg - theta) % P5 + P5) % P5);
        double wp[L], wn[L], sump = 0.0, sumn = 0.0;
        for (int v = 0; v < L; v++) {
            int shift_v = (v >= 32) ? 1 : 0;
            int base = ((invL_P5 * (qz - v) + shift_v) % P5 + P5) % P5;
            int ap = (base + th_pos) % P5;
            int an = (base + th_neg) % P5;
            int cb = child_bin(v, D_cert);
            double vp = V[v_idx(h, ap, cb, P5, NBIN)];
            double vn = V[v_idx(c_neg, an, cb, P5, NBIN)];
            if (a0 == 0 && is_dip_v(v, D_cert)) {
                vp = fmax(vp, V[v_idx(h, ap, cb - 1, P5, NBIN)]);
                vn = fmax(vn, V[v_idx(c_neg, an, cb - 1, P5, NBIN)]);
            }
            wp[v] = vp; wn[v] = vn;
            sump += vp; sumn += vn;
        }
        double best_p = 0.0, best_n = 0.0;
        for (int b = blo; b <= bhi; b++) {
            const double *f = F6_grid + (size_t)b * K + (size_t)a0 * L;
            double sp = 0.0, sn = 0.0;
            for (int v = 0; v < L; v++) { sp += f[v] * wp[v]; sn += f[v] * wn[v]; }
            if (sp > best_p) best_p = sp;
            if (sn > best_n) best_n = sn;
        }
        tot += p[i] * (best_p + pad * sump) + (i > 0 ? p[K - i] * (best_n + pad * sumn) : 0.0);
    }
    return tot;
}

static double eval_pass(const R4Plan *plan, const R4Plan *plan64,
                        const double *p, int P5, int NMOD, int D_cert, int fast_mode,
                        const double *V, double *U_pos,
                        int64_t theta, int d_mod, int invQ64, int invL_P5,
                        Cplx *Kpos_all, Cplx *Kneg_all, Cplx *Ppos, Cplx *Pneg, Cplx *Work,
                        int STRIDE, int do_audit) {
    int NFFT = plan->n;
    int NBIN = 2 * D_cert;
    int step = 128 / D_cert;
    double pad = fast_mode ? 0.0 : ((31000.0 / (8.0 * B * B) + 1e-6) / L);
    memset(U_pos, 0, (size_t)L * P5 * D_cert * sizeof(double));
    double tk0 = omp_get_wtime();

    /* 1. Build Kpos_all[g], Kneg_all[g] using PACKED 2-real-in-1-complex radix-4 FFT! */
    for (int g = 0; g < D_cert; g++) {
        int blo = fast_mode ? (step * g + step / 2) : bin_blo(g, D_cert);
        int bhi = fast_mode ? (step * g + step / 2) : bin_bhi(g, D_cert);
        Cplx *Kpos = Kpos_all + (size_t)g * L * STRIDE;
        Cplx *Kneg = Kneg_all + (size_t)g * L * STRIDE;

        #pragma omp parallel for schedule(static)
        for (int s = 0; s < L; s++) {
            int h = (s * invQ64) & 63;
            Cplx *kp = Kpos + (size_t)s * STRIDE;
            Cplx *kn = Kneg + (size_t)s * STRIDE;
            /* Pack real kp + i * kn into kn temporarily, FFT once, unpack into kp and kn! */
            memset(kn, 0, (size_t)NFFT * sizeof(Cplx));
            int c_neg = (h + 1) & 63;
            int th_pos = (int)((theta * h) % P5);
            int th_neg = (int)(((theta * c_neg - theta) % P5 + P5) % P5);

            for (int qz = 0; qz < P5; qz++) {
                double wp[L], wn[L], wp0[L], wn0[L];
                double sump = 0.0, sumn = 0.0, sump0 = 0.0, sumn0 = 0.0;
                for (int v = 0; v < L; v++) {
                    int shift_v = (v >= 32) ? 1 : 0;
                    int base = ((invL_P5 * (qz - v) + shift_v) % P5 + P5) % P5;
                    int ap = (base + th_pos) % P5;
                    int an = (base + th_neg) % P5;
                    int cb = child_bin(v, D_cert);
                    double vp = V[v_idx(h, ap, cb, P5, NBIN)];
                    double vn = V[v_idx(c_neg, an, cb, P5, NBIN)];
                    wp[v] = vp; wn[v] = vn;
                    sump += vp; sumn += vn;
                    if (is_dip_v(v, D_cert)) {
                        vp = fmax(vp, V[v_idx(h, ap, cb - 1, P5, NBIN)]);
                        vn = fmax(vn, V[v_idx(c_neg, an, cb - 1, P5, NBIN)]);
                    }
                    wp0[v] = vp; wn0[v] = vn;
                    sump0 += vp; sumn0 += vn;
                }
                int off_z = qz * Q;
                for (int a0 = 0; a0 < Q; a0++) {
                    const double *up = (a0 == 0) ? wp0 : wp;
                    const double *un = (a0 == 0) ? wn0 : wn;
                    double padp = pad * ((a0 == 0) ? sump0 : sump);
                    double padn = pad * ((a0 == 0) ? sumn0 : sumn);
                    double best_p = 0.0, best_n = 0.0;
                    for (int b = blo; b <= bhi; b++) {
                        const double *f = F6_grid + (size_t)b * K + (size_t)a0 * L;
                        double sp = 0.0, sn = 0.0;
                        #pragma omp simd reduction(+:sp,sn)
                        for (int v = 0; v < L; v++) { sp += f[v] * up[v]; sn += f[v] * un[v]; }
                        if (sp > best_p) best_p = sp;
                        if (sn > best_n) best_n = sn;
                    }
                    int z = off_z + a0;
                    Cplx packed = {best_p + padp, best_n + padn};
                    kn[z] = kn[z + NMOD] = packed;
                }
            }
            r4_exec(plan, kn, 0);
            kp[0] = (Cplx){kn[0].r, 0.0};
            kn[0] = (Cplx){kn[0].i, 0.0};
            int half = NFFT >> 1;
            kp[half] = (Cplx){kn[half].r, 0.0};
            kn[half] = (Cplx){kn[half].i, 0.0};
            for (int k = 1; k < half; k++) {
                Cplx zk = kn[k], zm = kn[NFFT - k];
                Cplx a = {0.5 * (zk.r + zm.r), 0.5 * (zk.i - zm.i)};
                Cplx b = {0.5 * (zk.i + zm.i), 0.5 * (zm.r - zk.r)};
                kp[k] = a; kp[NFFT - k] = (Cplx){a.r, -a.i};
                kn[k] = b; kn[NFFT - k] = (Cplx){b.r, -b.i};
            }
        }

        #pragma omp parallel for schedule(static)
        for (int t = 0; t < NFFT; t++) {
            Cplx colp[L], coln[L];
            for (int s = 0; s < L; s++) {
                colp[s] = Kpos[(size_t)s * STRIDE + t];
                coln[s] = Kneg[(size_t)s * STRIDE + t];
            }
            r4_exec(plan64, colp, 0);
            r4_exec(plan64, coln, 0);
            for (int s = 0; s < L; s++) {
                Kpos[(size_t)s * STRIDE + t] = colp[s];
                Kneg[(size_t)s * STRIDE + t] = coln[s];
            }
        }
    }
    double tk1 = omp_get_wtime();

    /* 2. Loop over c = 0..63 ONCE, packing Ppos+i*Pneg and Work[beta]+i*Work[beta+32]! */
    double worst_rat = 0.0;
    int chk_c = 0, chk_beta = 0, chk_g = 0, chk_X = 0;
    double tp_tot = 0.0, tm_tot = 0.0, tw_tot = 0.0;

    for (int c = 0; c < L; c++) {
        double tp0 = omp_get_wtime();
        #pragma omp parallel for schedule(static)
        for (int r = 0; r < L; r++) {
            Cplx *pp = Ppos + (size_t)r * STRIDE;
            Cplx *pn = Pneg + (size_t)r * STRIDE;
            memset(pn, 0, (size_t)NFFT * sizeof(Cplx));
            for (int k = r; k < Q; k += L) {
                int i = c + L * k;
                int pos = (int)(((int64_t)d_mod * k) % NMOD);
                int revp = NMOD - 1 - pos;
                pn[revp].r += p[i];
                if (i > 0) pn[revp].i += p[K - i];
            }
            r4_exec(plan, pn, 0);
            pp[0] = (Cplx){pn[0].r, 0.0};
            pn[0] = (Cplx){pn[0].i, 0.0};
            int half = NFFT >> 1;
            pp[half] = (Cplx){pn[half].r, 0.0};
            pn[half] = (Cplx){pn[half].i, 0.0};
            for (int k = 1; k < half; k++) {
                Cplx zk = pn[k], zm = pn[NFFT - k];
                Cplx a = {0.5 * (zk.r + zm.r), 0.5 * (zk.i - zm.i)};
                Cplx b = {0.5 * (zk.i + zm.i), 0.5 * (zm.r - zk.r)};
                pp[k] = a; pp[NFFT - k] = (Cplx){a.r, -a.i};
                pn[k] = b; pn[NFFT - k] = (Cplx){b.r, -b.i};
            }
        }
        #pragma omp parallel for schedule(static)
        for (int t = 0; t < NFFT; t++) {
            Cplx col_p[L], col_n[L];
            for (int r = 0; r < L; r++) {
                col_p[r] = Ppos[(size_t)r * STRIDE + t];
                col_n[r] = Pneg[(size_t)r * STRIDE + t];
            }
            r4_exec(plan64, col_p, 0);
            r4_exec(plan64, col_n, 0);
            for (int r = 0; r < L; r++) {
                Ppos[(size_t)r * STRIDE + t] = col_p[r];
                Pneg[(size_t)r * STRIDE + t] = col_n[r];
            }
        }
        tp_tot += omp_get_wtime() - tp0;

        for (int g = 0; g < D_cert; g++) {
            double tm0 = omp_get_wtime();
            const Cplx *Kpos = Kpos_all + (size_t)g * L * STRIDE;
            const Cplx *Kneg = Kneg_all + (size_t)g * L * STRIDE;

            /* Pack out_b[beta] + i * out_b[beta + 32] into Work[beta] (only 32 rows!) */
            #pragma omp parallel for schedule(static)
            for (int t = 0; t < NFFT; t++) {
                Cplx out_b[L];
                for (int f = 0; f < L; f++) {
                    Cplx cp = Ppos[(size_t)f * STRIDE + t];
                    Cplx cn = Pneg[(size_t)f * STRIDE + t];
                    Cplx kp = Kpos[(size_t)f * STRIDE + t];
                    Cplx kn = Kneg[(size_t)f * STRIDE + t];
                    out_b[f].r = (cp.r * kp.r - cp.i * kp.i) + (cn.r * kn.r - cn.i * kn.i);
                    out_b[f].i = (cp.r * kp.i + cp.i * kp.r) + (cn.r * kn.i + cn.i * kn.r);
                }
                r4_exec(plan64, out_b, 1);
                for (int beta = 0; beta < 32; beta++) {
                    Cplx a = out_b[beta], b = out_b[beta + 32];
                    Work[(size_t)beta * STRIDE + t] = (Cplx){a.r - b.i, a.i + b.r};
                }
            }
            double tw0 = omp_get_wtime();
            tm_tot += tw0 - tm0;

            double Uc[25] = {0};
            double best_cg = 0.0; int bc_beta = 0, bc_X = 0;
            #pragma omp parallel
            {
                double loc_Uc[25] = {0};
                double loc_best = 0.0; int lb = 0, lx = 0;
                #pragma omp for schedule(static)
                for (int beta = 0; beta < 32; beta++) {
                    Cplx *row = Work + (size_t)beta * STRIDE;
                    r4_exec(plan, row, 1);
                    for (int X = 0; X < NMOD; X++) {
                        Cplx v = row[X + NMOD - 1];
                        int a = X % P5;
                        double v0 = v.r, v1 = v.i;
                        if (v0 > loc_Uc[a]) loc_Uc[a] = v0;
                        if (v1 > loc_Uc[a]) loc_Uc[a] = v1;
                        double invV = 1.0 / V[v_idx(c, a, D_cert + g, P5, NBIN)];
                        double r0 = v0 * invV;
                        if (r0 > loc_best) { loc_best = r0; lb = beta; lx = X; }
                        double r1 = v1 * invV;
                        if (r1 > loc_best) { loc_best = r1; lb = beta + 32; lx = X; }
                    }
                }
                #pragma omp critical
                {
                    for (int a = 0; a < P5; a++) if (loc_Uc[a] > Uc[a]) Uc[a] = loc_Uc[a];
                    if (loc_best > best_cg) { best_cg = loc_best; bc_beta = lb; bc_X = lx; }
                }
            }
            tw_tot += omp_get_wtime() - tw0;
            for (int a = 0; a < P5; a++) U_pos[(c * P5 + a) * D_cert + g] = Uc[a];
            if (best_cg > worst_rat) {
                worst_rat = best_cg; chk_c = c; chk_beta = bc_beta; chk_g = g; chk_X = bc_X;
            }
        }
    }
    printf("    [timing] K=%.1fs P=%.1fs mul64=%.1fs invFFT=%.1fs\n", tk1 - tk0, tp_tot, tm_tot, tw_tot);

    if (do_audit) {
        double direct = audit_direct(p, V, P5, NMOD, D_cert, theta, d_mod, invQ64, invL_P5,
                                     chk_c, chk_beta, chk_g, fast_mode, chk_X);
        double fft_val = worst_rat * V[v_idx(chk_c, chk_X % P5, D_cert + chk_g, P5, NBIN)];
        double rel = fabs(direct - fft_val) / direct;
        printf("    [DIRECT AUDIT] (c=%d, beta=%d, g=%d, X=%d): direct=%.6f fft=%.6f rel_err=%.2e\n",
               chk_c, chk_beta, chk_g, chk_X, direct, fft_val, rel);
        assert(rel < 1e-6);
    }

    double mx = 0.0;
    for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) for (int g = 0; g < D_cert; g++) {
        double r = U_pos[(c * P5 + a) * D_cert + g] / V[v_idx(c, a, D_cert + g, P5, NBIN)];
        if (r > mx) mx = r;
    }
    return mx;
}

int main(int argc, char **argv) {
    /* Usage: ./weighted_fine poly q D_cert n_warm n_cert lam1 [lam2 ...] */
    assert(argc >= 7 && fegetround() == FE_TONEAREST);
    int q_lev = atoi(argv[2]);
    int D_cert = atoi(argv[3]);
    int n_warm = atoi(argv[4]);
    int n_cert = atoi(argv[5]);
    assert((q_lev == 1 || q_lev == 2) && (D_cert == 4 || D_cert == 8) && n_warm >= 0 && n_cert >= 1);

    int P5 = (q_lev == 1) ? 5 : 25;
    int NMOD = Q * P5;
    int bits = (q_lev == 1) ? 18 : 20;
    int NFFT = 1 << bits;
    int NBIN = 2 * D_cert;

    double t0 = omp_get_wtime();
    R4Plan plan, plan64;
    r4_init_mpfr(&plan, bits);
    r4_init_mpfr(&plan64, 6); /* 64 = 4^3 */
    build_F6_grid();

    FILE *fp = fopen(argv[1], "r");
    assert(fp);
    int m, count;
    assert(fscanf(fp, "%d%d", &m, &count) == 2 && m == M);
    double *p = calloc(K, sizeof(double));
    assert(p);
    for (int k = 0; k < count; k++) {
        int j; double x;
        assert(fscanf(fp, "%d%lf", &j, &x) == 2 && j >= 0 && j < K && isfinite(x));
        p[j] = fabs(x);
    }
    fclose(fp);

    int invQ64 = 1; while ((invQ64 * Q) % L != 1) invQ64++;
    int invL_P5 = 1; while ((invL_P5 * L) % P5 != 1) invL_P5++;
    int64_t inv4 = 1; while ((4 * inv4) % NMOD != 1) inv4++;

    int STRIDE = NFFT + 64; /* Break 64-way power-of-2 L1/L2 cache set aliasing! */
    Cplx *Kpos_all = malloc((size_t)D_cert * L * STRIDE * sizeof(Cplx));
    Cplx *Kneg_all = malloc((size_t)D_cert * L * STRIDE * sizeof(Cplx));
    Cplx *Ppos = malloc((size_t)L * STRIDE * sizeof(Cplx));
    Cplx *Pneg = malloc((size_t)L * STRIDE * sizeof(Cplx));
    Cplx *Work = malloc((size_t)32 * STRIDE * sizeof(Cplx)); /* Only 32 packed rows! */
    assert(Kpos_all && Kneg_all && Ppos && Pneg && Work);

    printf("Setup done in %.2fs (q=%d P5=%d Nmod=%d Nfft=%d D_cert=%d [%d-bin], threads=%d)\n",
           omp_get_wtime() - t0, q_lev, P5, NMOD, NFFT, D_cert, NBIN, omp_get_max_threads());
    fflush(stdout);

    double *V = calloc((size_t)L * P5 * NBIN, sizeof(double));
    double *U_pos = calloc((size_t)L * P5 * D_cert, sizeof(double));
    double *V1 = calloc((size_t)L * P5 * 2, sizeof(double));
    double *U1 = calloc((size_t)L * P5, sizeof(double));
    assert(V && U_pos && V1 && U1);

    double max_certified = 0.0;
    for (int argi = 6; argi < argc; argi++) {
        int64_t lam = atoll(argv[argi]);
        assert(lam % 5 != 0);
        int64_t theta = ((inv4 * (lam % NMOD)) % NMOD + NMOD) % NMOD;
        int d_mod = (int)((64LL * theta) % NMOD);

        printf("\n=== Certifying %d-bin q=%d cone lam=%lld (mod %d, theta=%lld, d=%d) ===\n",
               NBIN, q_lev, (long long)(lam % NMOD), NMOD, (long long)theta, d_mod);

        /* Phase 1: Ultra-fast 1-bin warm-start (D_cert=1, fast_mode=1) to converge V(c, a)! */
        for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) {
            V1[v_idx(c, a, 0, P5, 2)] = 1.0;
            V1[v_idx(c, a, 1, P5, 2)] = 1.0;
        }
        for (int it = 1; it <= n_warm; it++) {
            double mx = eval_pass(&plan, &plan64, p, P5, NMOD, 1, 1, V1, U1,
                                  theta, d_mod, invQ64, invL_P5,
                                  Kpos_all, Kneg_all, Ppos, Pneg, Work, STRIDE, 0);
            double rt = pow(mx, 1.0 / M);
            printf("  warm1 it %d: t_mid ~ %.7f (T^6 ~ %.4f) [%.1fs]\n", it, rt, mx, omp_get_wtime() - t0);
            double v0 = U1[0];
            for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++)
                V1[v_idx(c, a, 1, P5, 2)] = U1[c * P5 + a] / v0;
            reflect_V_from_pos(V1, d_mod, P5, 1);
            fflush(stdout);
        }

        /* Lift warm-started V1(c, a, pos/neg) to full NBIN bins */
        for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) {
            for (int g = 0; g < D_cert; g++)
                V[v_idx(c, a, D_cert + g, P5, NBIN)] = V1[v_idx(c, a, 1, P5, 2)];
        }
        reflect_V_from_pos(V, d_mod, P5, D_cert);

        /* Phase 2: Full rigorous CERT(ALL) iterations (all grid points + curvature guard + direct audit!) */
        double best_cert = 1e90;
        for (int it = 1; it <= n_cert; it++) {
            double mx = eval_pass(&plan, &plan64, p, P5, NMOD, D_cert, 0, V, U_pos,
                                  theta, d_mod, invQ64, invL_P5,
                                  Kpos_all, Kneg_all, Ppos, Pneg, Work, STRIDE, 1);
            double guard = (q_lev == 1) ? 1.0001 : 1.0005;
            double safe = mx * guard + 1e-3;
            double rt = checked_root(safe);
            if (rt < best_cert) best_cert = rt;
            double vmin = 1e90, vmax = 0.0;
            for (int idx = 0; idx < L * P5 * NBIN; idx++) {
                if (V[idx] < vmin) vmin = V[idx];
                if (V[idx] > vmax) vmax = V[idx];
            }
            printf("  CERT(ALL) it %d: t <= %.7f (T^6 <= %.4f) V in [%.4f, %.4f] [%.1fs]\n",
                   it, rt, safe, vmin, vmax, omp_get_wtime() - t0);
            assert(vmin > 0.005 && vmax < 200.0);
            double v0 = U_pos[0];
            for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) for (int g = 0; g < D_cert; g++)
                V[v_idx(c, a, D_cert + g, P5, NBIN)] = U_pos[(c * P5 + a) * D_cert + g] / v0;
            reflect_V_from_pos(V, d_mod, P5, D_cert);
            fflush(stdout);
        }
        printf("  >>> CERTIFIED %d-bin q=%d lam=%lld (mod %d): t <= %.7f <<<\n",
               NBIN, q_lev, (long long)(lam % NMOD), NMOD, best_cert);
        if (best_cert > max_certified) max_certified = best_cert;
        fflush(stdout);
    }

    printf("\n====================================================================\n");
    printf("MAX CERTIFIED %d-BIN q=%d BOUND OVER ALL %d CONES: t <= %.7f (elapsed %.1fs)\n",
           NBIN, q_lev, argc - 6, max_certified, omp_get_wtime() - t0);
    printf("====================================================================\n");

    free(V); free(U_pos); free(V1); free(U1);
    free(Kpos_all); free(Kneg_all); free(Ppos); free(Pneg); free(Work);
    free(F6_grid); free(p);
    r4_free(&plan); r4_free(&plan64);
    return 0;
}
