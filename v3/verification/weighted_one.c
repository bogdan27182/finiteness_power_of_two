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

enum {
    M = 6, Q = 15625, L = 64, K = Q * L, B = 256, BMAX = 129,
    P5 = 5, NMOD = Q * P5, NFFT = 262144, D_CERT = 8, NBIN = 16
};

typedef struct { double r, i; } Cplx;
typedef struct { int n, bits; Cplx *tw; int *rev; } FFTPlan;

static void fft_init_mpfr(FFTPlan *P, int bits) {
    P->bits = bits; P->n = 1 << bits;
    P->tw = calloc(P->n, sizeof(Cplx));
    P->rev = calloc(P->n, sizeof(int));
    assert(P->tw && P->rev);
    for (int j = 1; j < P->n; j++) P->rev[j] = (P->rev[j / 2] >> 1) | ((j % 2) << (bits - 1));
    mpfr_t z; mpfr_init2(z, 160);
    for (int h = 1; h < P->n; h *= 2) {
        for (int j = 0; j < h; j++) {
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_cospi(z, z, MPFR_RNDN); P->tw[h + j].r = mpfr_get_d(z, MPFR_RNDN);
            mpfr_set_ui(z, (unsigned long)j, MPFR_RNDN);
            mpfr_div_ui(z, z, (unsigned long)h, MPFR_RNDN);
            mpfr_sinpi(z, z, MPFR_RNDN); P->tw[h + j].i = mpfr_get_d(z, MPFR_RNDN);
        }
    }
    mpfr_clear(z);
}

static inline void fft_exec(const FFTPlan *P, Cplx *a, int inv) {
    int n = P->n;
    const int *rev = P->rev;
    const Cplx *tw = P->tw;
    for (int i = 0; i < n; i++) {
        int j = rev[i];
        if (i < j) { Cplx tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
    }
    for (int h = 1; h < n; h *= 2) {
        for (int i = 0; i < n; i += 2 * h) {
            for (int j = 0; j < h; j++) {
                Cplx w = tw[h + j];
                if (inv) w.i = -w.i;
                Cplx b = a[i + h + j], p = a[i + j];
                double r = b.r * w.r - b.i * w.i;
                double v = b.r * w.i + b.i * w.r;
                a[i + j] = (Cplx){p.r + r, p.i + v};
                a[i + j + h] = (Cplx){p.r - r, p.i - v};
            }
        }
    }
    if (inv) {
        double s = 1.0 / n;
        for (int i = 0; i < n; i++) { a[i].r *= s; a[i].i *= s; }
    }
}

/* F6_grid[b * K + a0 * L + v] = |F6((a0 + b/256 + Q*v)/K)| / L for 0 <= b <= BMAX */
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

static inline int sym_a(int c, int a, int d_mod) {
    if (c == 0) return (P5 - a) % P5;
    return (((P5 - a) + d_mod) % P5 + P5) % P5;
}

/* Fill negative bins 0..7 from positive bins 8..15 using exact order-2 symmetry! */
static void reflect_V_from_pos(double V[L][P5][NBIN], int d_mod) {
    for (int c = 0; c < L; c++) {
        int cp = (L - c) & 63;
        for (int a = 0; a < P5; a++) {
            int ap = sym_a(c, a, d_mod);
            for (int g = 0; g < D_CERT; g++) {
                V[cp][ap][7 - g] = V[c][a][8 + g];
            }
        }
    }
    /* Verify exact order-2 symmetry on all 16 bins */
    for (int c = 0; c < L; c++) {
        int cp = (L - c) & 63;
        for (int a = 0; a < P5; a++) {
            int ap = sym_a(c, a, d_mod);
            for (int b = 0; b < NBIN; b++)
                assert(V[c][a][b] == V[cp][ap][15 - b]);
        }
    }
}

/* Exact child bin for v in 0..63; at a0==0 and 4|v and v!=32 also take max with bin-1! */
static inline int child_bin(int v) {
    return (v < 32) ? (8 + (v >> 2)) : ((v - 32) >> 2);
}

/* Grid range [blo, bhi] for positive bin g in 0..7:
   g = 0..6: [16*g, 16*(g+1)] -> covers [g/16, (g+1)/16] exactly!
   g = 7:    [112, 129]       -> covers [7/16, 129/256] exactly! */
static inline int bin_blo(int g) { return 16 * g; }
static inline int bin_bhi(int g) { return (g == 7) ? BMAX : (16 * (g + 1)); }

static double audit_direct(const double *p, const double V[L][P5][NBIN],
                           int64_t theta, int d_mod, int invQ64, int invL_P5,
                           int c, int beta, int g, int fast_mode, int X) {
    int blo = fast_mode ? (16 * g + 8) : bin_blo(g);
    int bhi = fast_mode ? (16 * g + 8) : bin_bhi(g);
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
            int cb = child_bin(v);
            double vp = V[h][ap][cb], vn = V[c_neg][an][cb];
            if (a0 == 0 && (v & 3) == 0 && v != 32) {
                vp = fmax(vp, V[h][ap][cb - 1]);
                vn = fmax(vn, V[c_neg][an][cb - 1]);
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

static double eval_pass(const FFTPlan *plan, const FFTPlan *plan64,
                        const double *p, int fast_mode,
                        const double V[L][P5][NBIN], double U_pos[L][P5][D_CERT],
                        int64_t theta, int d_mod, int invQ64, int invL_P5,
                        Cplx *Kpos_all, Cplx *Kneg_all, Cplx *Ppos, Cplx *Pneg, Cplx *Work,
                        int do_audit) {
    double pad = fast_mode ? 0.0 : ((31000.0 / (8.0 * B * B) + 1e-6) / L);
    memset(U_pos, 0, L * P5 * D_CERT * sizeof(double));

    /* 1. Build Kpos_all[g], Kneg_all[g] for g = 0..7 (NOTE: wp[v], wn[v] depend ONLY on h, qz, a0==0, NOT on g!) */
    for (int g = 0; g < D_CERT; g++) {
        int blo = fast_mode ? (16 * g + 8) : bin_blo(g);
        int bhi = fast_mode ? (16 * g + 8) : bin_bhi(g);
        Cplx *Kpos = Kpos_all + (size_t)g * L * NFFT;
        Cplx *Kneg = Kneg_all + (size_t)g * L * NFFT;

        #pragma omp parallel for schedule(static)
        for (int s = 0; s < L; s++) {
            int h = (s * invQ64) & 63;
            Cplx *kp = Kpos + (size_t)s * NFFT;
            Cplx *kn = Kneg + (size_t)s * NFFT;
            memset(kp, 0, (size_t)NFFT * sizeof(Cplx));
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
                    int cb = child_bin(v);
                    double vp = V[h][ap][cb], vn = V[c_neg][an][cb];
                    wp[v] = vp; wn[v] = vn;
                    sump += vp; sumn += vn;
                    if ((v & 3) == 0 && v != 32) {
                        vp = fmax(vp, V[h][ap][cb - 1]);
                        vn = fmax(vn, V[c_neg][an][cb - 1]);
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
                    kp[z].r = kp[z + NMOD].r = best_p + padp;
                    kn[z].r = kn[z + NMOD].r = best_n + padn;
                }
            }
            fft_exec(plan, kp, 0);
            fft_exec(plan, kn, 0);
        }

        #pragma omp parallel for schedule(static)
        for (int t = 0; t < NFFT; t++) {
            Cplx colp[L], coln[L];
            for (int s = 0; s < L; s++) {
                colp[s] = Kpos[(size_t)s * NFFT + t];
                coln[s] = Kneg[(size_t)s * NFFT + t];
            }
            fft_exec(plan64, colp, 0);
            fft_exec(plan64, coln, 0);
            for (int s = 0; s < L; s++) {
                Kpos[(size_t)s * NFFT + t] = colp[s];
                Kneg[(size_t)s * NFFT + t] = coln[s];
            }
        }
    }

    /* 2. Loop over c = 0..63 ONCE, sharing Ppos/Pneg across all 8 bins g = 0..7! */
    double worst_rat = 0.0;
    int chk_c = 0, chk_beta = 0, chk_g = 0, chk_X = 0;

    for (int c = 0; c < L; c++) {
        #pragma omp parallel for schedule(static)
        for (int r = 0; r < L; r++) {
            Cplx *pp = Ppos + (size_t)r * NFFT;
            Cplx *pn = Pneg + (size_t)r * NFFT;
            memset(pp, 0, (size_t)NFFT * sizeof(Cplx));
            memset(pn, 0, (size_t)NFFT * sizeof(Cplx));
            for (int k = r; k < Q; k += L) {
                int i = c + L * k;
                int pos = (int)(((int64_t)d_mod * k) % NMOD);
                int revp = NMOD - 1 - pos;
                pp[revp].r += p[i];
                if (i > 0) pn[revp].r += p[K - i];
            }
            fft_exec(plan, pp, 0);
            fft_exec(plan, pn, 0);
        }
        #pragma omp parallel for schedule(static)
        for (int t = 0; t < NFFT; t++) {
            Cplx col_p[L], col_n[L];
            for (int r = 0; r < L; r++) {
                col_p[r] = Ppos[(size_t)r * NFFT + t];
                col_n[r] = Pneg[(size_t)r * NFFT + t];
            }
            fft_exec(plan64, col_p, 0);
            fft_exec(plan64, col_n, 0);
            for (int r = 0; r < L; r++) {
                Ppos[(size_t)r * NFFT + t] = col_p[r];
                Pneg[(size_t)r * NFFT + t] = col_n[r];
            }
        }

        for (int g = 0; g < D_CERT; g++) {
            const Cplx *Kpos = Kpos_all + (size_t)g * L * NFFT;
            const Cplx *Kneg = Kneg_all + (size_t)g * L * NFFT;

            #pragma omp parallel for schedule(static)
            for (int t = 0; t < NFFT; t++) {
                Cplx out_b[L];
                for (int f = 0; f < L; f++) {
                    Cplx cp = Ppos[(size_t)f * NFFT + t];
                    Cplx cn = Pneg[(size_t)f * NFFT + t];
                    Cplx kp = Kpos[(size_t)f * NFFT + t];
                    Cplx kn = Kneg[(size_t)f * NFFT + t];
                    out_b[f].r = (cp.r * kp.r - cp.i * kp.i) + (cn.r * kn.r - cn.i * kn.i);
                    out_b[f].i = (cp.r * kp.i + cp.i * kp.r) + (cn.r * kn.i + cn.i * kn.r);
                }
                fft_exec(plan64, out_b, 1);
                for (int beta = 0; beta < L; beta++)
                    Work[(size_t)beta * NFFT + t] = out_b[beta];
            }

            double Uc[P5] = {0};
            double best_cg = 0.0; int bc_beta = 0, bc_X = 0;
            #pragma omp parallel
            {
                double loc_Uc[P5] = {0};
                double loc_best = 0.0; int lb = 0, lx = 0;
                #pragma omp for schedule(static)
                for (int beta = 0; beta < L; beta++) {
                    Cplx *row = Work + (size_t)beta * NFFT;
                    fft_exec(plan, row, 1);
                    for (int X = 0; X < NMOD; X++) {
                        double val = row[X + NMOD - 1].r;
                        int a = X % P5;
                        if (val > loc_Uc[a]) loc_Uc[a] = val;
                        double rat = val / V[c][a][8 + g];
                        if (rat > loc_best) { loc_best = rat; lb = beta; lx = X; }
                    }
                }
                #pragma omp critical
                {
                    for (int a = 0; a < P5; a++) if (loc_Uc[a] > Uc[a]) Uc[a] = loc_Uc[a];
                    if (loc_best > best_cg) { best_cg = loc_best; bc_beta = lb; bc_X = lx; }
                }
            }
            for (int a = 0; a < P5; a++) U_pos[c][a][g] = Uc[a];
            if (best_cg > worst_rat) {
                worst_rat = best_cg; chk_c = c; chk_beta = bc_beta; chk_g = g; chk_X = bc_X;
            }
        }
    }

    if (do_audit) {
        for (int c = 0; c < L; c++) {
            int cp = (L - c) & 63;
            for (int a = 0; a < P5; a++) {
                int ap = sym_a(c, a, d_mod);
                for (int b = 0; b < NBIN; b++)
                    assert(fabs(V[c][a][b] - V[cp][ap][15 - b]) <= 1e-14 * V[c][a][b]);
            }
        }
        double direct = audit_direct(p, V, theta, d_mod, invQ64, invL_P5,
                                     chk_c, chk_beta, chk_g, fast_mode, chk_X);
        double fft_val = worst_rat * V[chk_c][chk_X % P5][8 + chk_g];
        double rel = fabs(direct - fft_val) / direct;
        printf("    [DIRECT AUDIT] (c=%d, beta=%d, g=%d, X=%d): direct=%.6f fft=%.6f rel_err=%.2e\n",
               chk_c, chk_beta, chk_g, chk_X, direct, fft_val, rel);
        assert(rel < 1e-6);
    }

    double mx = 0.0;
    for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) for (int g = 0; g < D_CERT; g++) {
        double r = U_pos[c][a][g] / V[c][a][8 + g];
        if (r > mx) mx = r;
    }
    return mx;
}

int main(int argc, char **argv) {
    /* Usage: ./weighted_one poly n_fast n_cert lam1 [lam2 ...] */
    assert(argc >= 5 && fegetround() == FE_TONEAREST);
    int n_fast = atoi(argv[2]), n_cert = atoi(argv[3]);
    assert(n_fast >= 1 && n_cert >= 1);
    double t0 = omp_get_wtime();

    FFTPlan plan, plan64;
    fft_init_mpfr(&plan, 18);
    fft_init_mpfr(&plan64, 6);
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

    Cplx *Kpos_all = malloc((size_t)D_CERT * L * NFFT * sizeof(Cplx));
    Cplx *Kneg_all = malloc((size_t)D_CERT * L * NFFT * sizeof(Cplx));
    Cplx *Ppos = malloc((size_t)L * NFFT * sizeof(Cplx));
    Cplx *Pneg = malloc((size_t)L * NFFT * sizeof(Cplx));
    Cplx *Work = malloc((size_t)L * NFFT * sizeof(Cplx));
    assert(Kpos_all && Kneg_all && Ppos && Pneg && Work);

    printf("Setup done in %.2fs (16-bin delta + coupled q=1, 5120 states)\n", omp_get_wtime() - t0);
    fflush(stdout);

    double max_certified = 0.0;
    for (int argi = 4; argi < argc; argi++) {
        int64_t lam = atoll(argv[argi]);
        assert(lam % 5 != 0);
        int64_t theta = ((inv4 * (lam % NMOD)) % NMOD + NMOD) % NMOD;
        int d_mod = (int)((64LL * theta) % NMOD);
        double V[L][P5][NBIN], U_pos[L][P5][D_CERT];
        for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++)
            for (int b = 0; b < NBIN; b++) V[c][a][b] = 1.0;

        printf("\n=== Certifying 16-bin q=1 cone lam=%lld (mod 78125, theta=%lld, d=%d) ===\n",
               (long long)(lam % NMOD), (long long)theta, d_mod);
        double best_cert = 1e90;
        for (int it = 1; it <= n_fast + n_cert; it++) {
            int fast_mode = (it <= n_fast);
            int do_audit = (it > n_fast);
            double mx = eval_pass(&plan, &plan64, p, fast_mode, V, U_pos,
                                  theta, d_mod, invQ64, invL_P5,
                                  Kpos_all, Kneg_all, Ppos, Pneg, Work, do_audit);
            double safe = mx * 1.0001 + 1e-3;
            double rt = checked_root(safe);
            if (!fast_mode && rt < best_cert) best_cert = rt;
            printf("  %s it %d: t <= %.7f (T^6 <= %.4f) V[0][0..4][bin8]=(%.3f,%.3f,%.3f,%.3f,%.3f) [%.1fs]\n",
                   fast_mode ? "fast(mid)" : "CERT(ALL)", it, rt, safe,
                   V[0][0][8], V[0][1][8], V[0][2][8], V[0][3][8], V[0][4][8], omp_get_wtime() - t0);
            double v0 = U_pos[0][0][0];
            for (int c = 0; c < L; c++) for (int a = 0; a < P5; a++) for (int g = 0; g < D_CERT; g++) {
                V[c][a][8 + g] = U_pos[c][a][g] / v0;
                assert(V[c][a][8 + g] > 0.01 && V[c][a][8 + g] < 100.0);
            }
            reflect_V_from_pos(V, d_mod);
            fflush(stdout);
        }
        printf("  >>> CERTIFIED 16-bin q=1 lam=%lld (mod 78125): t <= %.7f <<<\n",
               (long long)(lam % NMOD), best_cert);
        if (best_cert > max_certified) max_certified = best_cert;
        fflush(stdout);
    }

    printf("\n====================================================================\n");
    printf("MAX CERTIFIED 16-BIN q=1 BOUND OVER ALL %d CONES: t <= %.7f (elapsed %.1fs)\n",
           argc - 4, max_certified, omp_get_wtime() - t0);
    printf("====================================================================\n");

    free(Kpos_all); free(Kneg_all); free(Ppos); free(Pneg); free(Work);
    free(F6_grid); free(p);
    free(plan.tw); free(plan.rev); free(plan64.tw); free(plan64.rev);
    return 0;
}
