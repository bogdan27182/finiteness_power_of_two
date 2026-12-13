// Tree search for m <= N with all decimal digits of 2^m in {0..4}.
// Node at depth j: residue class r mod P_j (P_0=1, P_j=4*5^(j-1)) such that digits 0..j-1 of 2^e
// are <=4 for every exponent e = r mod P_j with e >= j.  Digit j of 2^e is <=4  iff  (2^(e-j-1) mod
// 5^(j+1)) < 5^(j+1)/2. State: Z = 2^(r-j-1) mod M, M = 5^81, stored in base B = 5^27 (3 limbs).
// Children of (j,r): r' = r + t*P_j (t=0..4; t=0..3 at the root), test value V = Z * G_j^t, G_j =
// 2^(P_j); child state = V/2.  Subtrees with r' > N are pruned (all exponents in the class are >=
// r'). The decisive output is the number of survivors at level 80. Check exponents below 320
// separately. The short solutions printed by this program are a diagnostic and do not enter the
// count at any level.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <gmp.h>
#include <omp.h>
typedef unsigned long long u64;
typedef unsigned __int128 u128;
#define JMAX 80
static const u64 B = 7450580596923828125ULL; // 5^27
typedef struct {
    u64 l[3];
} Z3;
static u64 pow5[28];
static Z3 G[JMAX + 1][5];
static u128 P[JMAX + 1];
static int Pvalid[JMAX + 1];
static u128 N;
static inline u64 divB(u128 p, u64 *rem) {
#if defined(__x86_64__)
    u64 lo = (u64)p, hi = (u64)(p >> 64), q, r;
    __asm__("divq %[d]" : "=a"(q), "=d"(r) : "a"(lo), "d"(hi), [d] "r"(B) : "cc");
    *rem = r;
    return q;
#else
    *rem = (u64)(p % B);
    return (u64)(p / B);
#endif
}
static inline u64 mul_c0(const Z3 *a, const Z3 *b, u64 *k0) {
    u64 r;
    *k0 = divB((u128)a->l[0] * b->l[0], &r);
    return r;
}
static inline void mul_rest(const Z3 *a, const Z3 *b, u64 k0, Z3 *c) { // c->l[0] already set
    u64 r, k1 = divB((u128)a->l[0] * b->l[1] + (u128)a->l[1] * b->l[0] + k0, &r);
    c->l[1] = r;
    u64 r2;
    divB((u128)a->l[0] * b->l[2] + (u128)a->l[1] * b->l[1], &r2);
    divB((u128)a->l[2] * b->l[0] + r2 + k1, &r);
    c->l[2] = r;
}
// Test whether (V mod 5^k) < 5^k/2.
static inline int test_low(u64 c0, int k) {
    u64 p = pow5[k];
    u64 v = (k == 27) ? c0 : c0 % p;
    return 2 * v < p;
} // k<=27 (2v < 2^64 since v<5^27<2^63)
static inline int test_full(const Z3 *V, int k) {
    if (k <= 27)
        return test_low(V->l[0], k);
    if (k <= 54) {
        u64 p = pow5[k - 27];
        u64 h = (k == 54) ? V->l[1] : V->l[1] % p;
        if (2 * h + 2 <= p)
            return 1;
        if (2 * h >= p + 1)
            return 0; /* p-2h==1 */
        return 2 * V->l[0] < B;
    }
    {
        u64 p = pow5[k - 54];
        u64 h = (k == 81) ? V->l[2] : V->l[2] % p;
        if (2 * h + 2 <= p)
            return 1;
        if (2 * h >= p + 1)
            return 0;
        if (2 * V->l[1] + 2 <= B)
            return 1;
        if (2 * V->l[1] >= B + 1)
            return 0;
        return 2 * V->l[0] < B;
    }
}
static inline void halve(const Z3 *V, Z3 *out) {
    u64 odd = (V->l[0] ^ V->l[1] ^ V->l[2]) & 1ULL;
    u64 t2 = odd * B + V->l[2];
    out->l[2] = t2 >> 1;
    u64 t1 = (t2 & 1) * B + V->l[1];
    out->l[1] = t1 >> 1;
    u64 t0 = (t1 & 1) * B + V->l[0];
    out->l[0] = t0 >> 1;
}
typedef struct {
    u64 cnt[JMAX + 2];
    int maxdepth;
    u128 maxr;
    u128 sol[64];
    int nsol;
    u128 unres[64];
    int nunres;
} Stats;
static inline int ndigits2pow(u64 r) {
    return (int)floorl((long double)r * 0.30102999566398119521373889472449L) + 1;
}
static void dfs(int j, u128 r, const Z3 *Z, Stats *S) {
    S->cnt[j]++;
    if (j > S->maxdepth) {
        S->maxdepth = j;
        S->maxr = r;
    }
    if (r <= 260 && r >= 1 && j == ndigits2pow((u64)r)) {
        if (S->nsol < 64)
            S->sol[S->nsol++] = r;
    }
    if (j == JMAX) {
        if (S->nunres < 64)
            S->unres[S->nunres++] = r;
        return;
    }
    int nt = (j == 0) ? 4 : 5;
    int k = j + 1;
    for (int t = 0; t < nt; t++) {
        u128 r2 = r;
        if (t > 0) {
            if (!Pvalid[j])
                break;
            r2 = r + (u128)t * P[j];
            if (r2 > N)
                break;
        }
        Z3 V;
        if (t == 0) {
            V = *Z;
            if (!test_full(&V, k))
                continue;
        } else if (k <= 27) {
            u64 k0;
            u64 c0 = mul_c0(Z, &G[j][t], &k0);
            if (!test_low(c0, k))
                continue;
            V.l[0] = c0;
            mul_rest(Z, &G[j][t], k0, &V);
        } else {
            u64 k0;
            V.l[0] = mul_c0(Z, &G[j][t], &k0);
            mul_rest(Z, &G[j][t], k0, &V);
            if (!test_full(&V, k))
                continue;
        }
        Z3 C;
        halve(&V, &C);
        dfs(j + 1, r2, &C, S);
    }
}
static void to_limbs(mpz_t x, Z3 *z) {
    mpz_t q, r, b;
    mpz_inits(q, r, b, NULL);
    mpz_set_str(b, "7450580596923828125", 10);
    mpz_set(q, x);
    for (int i = 0; i < 3; i++) {
        mpz_tdiv_qr(q, r, q, b);
        z->l[i] = mpz_get_ui(r);
    }
    mpz_clears(q, r, b, NULL);
}
typedef struct {
    int j;
    u128 r;
    Z3 Z;
} Node;
static Node *front;
static long nfront, capfront;
static void collect(int j, u128 r, const Z3 *Z, Stats *S,
                    int depth) { // like dfs but stops at 'depth' and stores nodes
    if (j == depth) {
        if (nfront == capfront) {
            capfront *= 2;
            front = realloc(front, capfront * sizeof(Node));
        }
        front[nfront].j = j;
        front[nfront].r = r;
        front[nfront].Z = *Z;
        nfront++;
        return;
    }
    S->cnt[j]++;
    if (j > S->maxdepth) {
        S->maxdepth = j;
        S->maxr = r;
    }
    if (r <= 260 && r >= 1 && j == ndigits2pow((u64)r)) {
        if (S->nsol < 64)
            S->sol[S->nsol++] = r;
    }
    int nt = (j == 0) ? 4 : 5;
    int k = j + 1;
    for (int t = 0; t < nt; t++) {
        u128 r2 = r;
        if (t > 0) {
            if (!Pvalid[j])
                break;
            r2 = r + (u128)t * P[j];
            if (r2 > N)
                break;
        }
        Z3 V;
        if (t == 0)
            V = *Z;
        else {
            u64 k0;
            V.l[0] = mul_c0(Z, &G[j][t], &k0);
            mul_rest(Z, &G[j][t], k0, &V);
        }
        if (!test_full(&V, k))
            continue;
        Z3 C;
        halve(&V, &C);
        collect(j + 1, r2, &C, S, depth);
    }
}
static void pr128(u128 x) {
    char buf[64];
    int i = 63;
    buf[i] = 0;
    if (x == 0) {
        printf("0");
        return;
    }
    while (x) {
        buf[--i] = '0' + (int)(x % 10);
        x /= 10;
    }
    printf("%s", buf + i);
}
int main(int argc, char **argv) {
    if (argc != 2 || !*argv[1] || strspn(argv[1], "0123456789") != strlen(argv[1])) {
        fprintf(stderr, "usage: %s N (decimal integer up to 10^21)\n", argv[0]);
        return 2;
    }
    const u128 limit = (u128)1000000000000000000ULL * 1000;
    for (const char *p = argv[1]; *p; p++) {
        N = N * 10 + (*p - '0');
        if (N > limit) {
            fprintf(stderr, "N exceeds 10^21\n");
            return 2;
        }
    }
    pow5[0] = 1;
    for (int i = 1; i <= 27; i++)
        pow5[i] = pow5[i - 1] * 5;
    mpz_t M, g, x, e;
    mpz_inits(M, g, x, e, NULL);
    mpz_ui_pow_ui(M, 5, 81);
    // G_0 = 2 (root: lifts t=0..3), G_j = 2^(4*5^(j-1))
    mpz_set_ui(g, 2);
    for (int t = 1; t < 4; t++) {
        mpz_powm_ui(x, g, t, M);
        to_limbs(x, &G[0][t]);
    }
    mpz_set_ui(g, 16); // 2^4
    P[0] = 1;
    Pvalid[0] = 1;
    for (int j = 1; j <= JMAX; j++) {
        for (int t = 1; t < 5; t++) {
            mpz_powm_ui(x, g, t, M);
            to_limbs(x, &G[j][t]);
        }
        mpz_powm_ui(g, g, 5, M);
        if (j == 1) {
            P[1] = 4;
            Pvalid[1] = 1;
        } else {
            Pvalid[j] = Pvalid[j - 1] && (P[j - 1] < ((u128)1 << 120) / 5);
            P[j] = Pvalid[j] ? P[j - 1] * 5 : 0;
        }
    }
    Z3 Zroot;
    mpz_set_ui(x, 2);
    mpz_invert(x, x, M);
    to_limbs(x, &Zroot);
    Stats tot;
    memset(&tot, 0, sizeof(tot));
    capfront = 1 << 16;
    front = malloc(capfront * sizeof(Node));
    nfront = 0;
    int split = 11;
    double t0 = omp_get_wtime();
    collect(0, 0, &Zroot, &tot, split);
#pragma omp parallel
    {
        Stats S;
        memset(&S, 0, sizeof(S));
#pragma omp for schedule(dynamic, 4)
        for (long i = 0; i < nfront; i++)
            dfs(front[i].j, front[i].r, &front[i].Z, &S);
#pragma omp critical
        {
            for (int j = 0; j <= JMAX + 1; j++)
                tot.cnt[j] += S.cnt[j];
            if (S.maxdepth > tot.maxdepth) {
                tot.maxdepth = S.maxdepth;
                tot.maxr = S.maxr;
            }
            for (int i = 0; i < S.nsol && tot.nsol < 64; i++)
                tot.sol[tot.nsol++] = S.sol[i];
            for (int i = 0; i < S.nunres && tot.nunres < 64; i++)
                tot.unres[tot.nunres++] = S.unres[i];
        }
    }
    double t1 = omp_get_wtime();
    printf("N = ");
    pr128(N);
    printf("\n");
    printf("solutions m>=1 (m=0 is a solution too, checked by hand): ");
    for (int i = 0; i < tot.nsol; i++) {
        pr128(tot.sol[i]);
        printf(" ");
    }
    printf("\n");
    printf("unresolved chains surviving to depth %d: %d\n", JMAX, tot.nunres);
    for (int i = 0; i < tot.nunres; i++) {
        pr128(tot.unres[i]);
        printf("\n");
    }
    printf("deepest node: depth %d at r = ", tot.maxdepth);
    pr128(tot.maxr);
    printf("\n");
    u64 total = 0;
    printf("nodes per depth (classes with representative <= N):\n");
    for (int j = 0; j <= JMAX; j++) {
        if (tot.cnt[j]) {
            printf("  depth %2d: %llu\n", j, tot.cnt[j]);
            total += tot.cnt[j];
        }
    }
    printf("total nodes %llu, time %.1f s, threads %d\n", total, t1 - t0, omp_get_max_threads());
    free(front);
    mpz_clears(M, g, x, e, NULL);
    return tot.cnt[JMAX] != 0;
}
