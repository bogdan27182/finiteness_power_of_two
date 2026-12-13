/*
 * Independent tree search for powers of 2 with all decimal digits in {0,1,2,3,4}.
 * The original implementation was generated with Gemini independently of bounded.c.
 *
 * Mathematical basis:
 *   For m >= j >= 1, digit (j-1) (0-indexed from units digit) of 2^m is <= 4 iff
 *       q_j(m) := (2^(m - j) mod 5^j) <= (5^j - 1) / 2.
 *   Since 2 is a primitive root mod 5^j, the last j digits of 2^m (for m >= j)
 *   depend only on r = m mod P_j, where P_j = 4 * 5^(j-1).
 *   For every m >= 1, the number of decimal digits d(m) = floor(m*log10(2)) + 1 <= m,
 *   so m >= 1 is a solution iff it passes q_j(m) <= (5^j - 1)/2 for all j = 1..d(m).
 *   (m = 0 is checked separately: 2^0 = 1 has all digits <= 4.)
 *
 * Arithmetic:
 *   - Depths 1..27 use residues modulo 5^27 with 128-bit products.
 *   - Depths 28..54 use 128-bit modular arithmetic.
 *   - Depths 55..105 use four 64-bit limbs.
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <inttypes.h>
#include <string.h>
#include <math.h>
#include <omp.h>

typedef unsigned __int128 u128;

#define MAX_DEPTH 120
#define FAST_K 27      /* 5^27 = 7,450,580,596,923,828,125 < 2^63 */
#define MED_K 54       /* 5^54 = 5.551e37 < 2^126 */
#define SPLIT_DEPTH 10 /* parallelization split depth */

static uint64_t pow5_64[FAST_K + 1];
static uint64_t P_64[FAST_K + 1];    /* P_j = 4 * 5^(j-1) for j >= 1 */
static uint64_t step_64[FAST_K + 1]; /* 2^{P_j} mod 5^FAST_K */
static u128 pow5_128[MED_K + 1];

static uint64_t N_LIMIT = 0;
static int CUTOFF_J = 0; /* smallest j >= 1 with P_j > N_LIMIT */

/* Exact overflow-free (a * b) % m for 128-bit m < 2^127 */
static inline u128 mulmod128(u128 a, u128 b, u128 m) {
    a %= m;
    b %= m;
    u128 res = 0;
    while (b > 0) {
        if (b & 1) {
            res += a;
            if (res >= m)
                res -= m;
        }
        a <<= 1;
        if (a >= m)
            a -= m;
        b >>= 1;
    }
    return res;
}

static u128 powmod128(u128 base, uint64_t exp, u128 mod) {
    u128 res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1)
            res = mulmod128(res, base, mod);
        base = mulmod128(base, base, mod);
        exp >>= 1;
    }
    return res;
}

static uint64_t powmod64(uint64_t base, uint64_t exp, uint64_t mod) {
    uint64_t res = 1;
    base %= mod;
    while (exp > 0) {
        if (exp & 1)
            res = (uint64_t)((u128)res * base % mod);
        base = (uint64_t)((u128)base * base % mod);
        exp >>= 1;
    }
    return res;
}

/* Four limbs suffice for 2*5^105, including the addition in modular doubling. */
#define NLIMBS 4
typedef struct {
    uint64_t w[NLIMBS];
} u256;

static int u256_cmp(u256 a, u256 b) {
    for (int i = NLIMBS - 1; i >= 0; i--) {
        if (a.w[i] != b.w[i])
            return (a.w[i] > b.w[i]) ? 1 : -1;
    }
    return 0;
}
static u256 u256_add(u256 a, u256 b) {
    u256 r;
    u128 c = 0;
    for (int i = 0; i < NLIMBS; i++) {
        c += (u128)a.w[i] + b.w[i];
        r.w[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}
static u256 u256_sub(u256 a, u256 b) {
    u256 r;
    u128 borrow = 0;
    for (int i = 0; i < NLIMBS; i++) {
        u128 ai = a.w[i], bi = (u128)b.w[i] + borrow;
        if (ai >= bi) {
            r.w[i] = (uint64_t)(ai - bi);
            borrow = 0;
        } else {
            r.w[i] = (uint64_t)((((u128)1 << 64) + ai) - bi);
            borrow = 1;
        }
    }
    return r;
}
static u256 u256_mul_small(u256 a, uint64_t k) {
    u256 r;
    u128 c = 0;
    for (int i = 0; i < NLIMBS; i++) {
        c += (u128)a.w[i] * k;
        r.w[i] = (uint64_t)c;
        c >>= 64;
    }
    return r;
}
static u256 u256_div2(u256 a) {
    u256 r;
    for (int i = 0; i < NLIMBS; i++) {
        r.w[i] = (a.w[i] >> 1) | ((i + 1 < NLIMBS) ? (a.w[i + 1] << 63) : 0);
    }
    return r;
}
static u256 u256_mulmod(u256 a, u256 b, u256 m) {
    u256 res = {{0, 0, 0, 0}};
    u256 cur = a;
    for (int i = 0; i < NLIMBS; i++) {
        uint64_t bw = b.w[i];
        for (int bit = 0; bit < 64; bit++) {
            if (bw & 1ULL) {
                res = u256_add(res, cur);
                if (u256_cmp(res, m) >= 0)
                    res = u256_sub(res, m);
            }
            cur = u256_add(cur, cur);
            if (u256_cmp(cur, m) >= 0)
                cur = u256_sub(cur, m);
            bw >>= 1;
        }
    }
    return res;
}
static u256 u256_pow2mod(uint64_t exp, u256 m) {
    u256 res = {{1, 0, 0, 0}};
    u256 base = {{2, 0, 0, 0}};
    while (exp > 0) {
        if (exp & 1)
            res = u256_mulmod(res, base, m);
        base = u256_mulmod(base, base, m);
        exp >>= 1;
    }
    return res;
}

/* Check if digit j (1-indexed) of 2^m is <= 4 for j <= 105 using u256 */
static int check_digit_u256(uint64_t m, int j) {
    if (m < (uint64_t)j)
        return 0; /* beyond m digits */
    u256 mod = {{1, 0, 0, 0}};
    for (int i = 0; i < j; i++)
        mod = u256_mul_small(mod, 5);
    u256 q = u256_pow2mod(m - (uint64_t)j, mod);
    u256 half = u256_div2(mod); /* floor(5^j / 2) = (5^j - 1)/2 */
    return u256_cmp(q, half) <= 0;
}

/* Length diagnostic for small powers. No level count depends on floating point. */
static inline uint64_t num_digits_2m(uint64_t m) {
    /* For small m, exact; for large m, floor(m * log10(2)) + 1 */
    if (m <= 63) {
        uint64_t v = 1ULL << m;
        uint64_t d = 0;
        while (v > 0) {
            d++;
            v /= 10;
        }
        return d;
    }
    long double x = (long double)m * 0.301029995663981195213738894724493027L;
    return (uint64_t)floorl(x) + 1;
}

typedef struct {
    uint64_t counts[MAX_DEPTH + 1];
    int max_depth;
    uint64_t max_depth_r;
    uint64_t solutions[64];
    int n_sol;
    uint64_t unresolved;
} Stats;

/* Extend a single candidate m >= 1 starting from depth j (already verified for 1..j,
 * and we have y = 2^(m - j) mod 5^FAST_K). */
static void extend_single(uint64_t m, int j, uint64_t y, Stats *st) {
    uint64_t dm = num_digits_2m(m);
    if ((uint64_t)j >= dm && m >= (uint64_t)j) {
        /* All dm digits of 2^m are <= 4! */
        if (st->n_sol < 64)
            st->solutions[st->n_sol++] = m;
    }

    /* Phase 1: fast 64-bit extension up to FAST_K (27) */
    uint64_t M64 = pow5_64[FAST_K];
    while (j < FAST_K) {
        /* y_next = y * 2^{-1} mod M64 */
        y = (y & 1ULL) ? ((y + M64) >> 1) : (y >> 1);
        j++;
        if (m < (uint64_t)j)
            return; /* 2^m has <= m digits, already checked solution above */
        uint64_t q = y % pow5_64[j];
        if (q > (pow5_64[j] >> 1))
            return;
        st->counts[j]++;
        if (j > st->max_depth) {
            st->max_depth = j;
            st->max_depth_r = m;
        }
        if ((uint64_t)j >= dm && m >= (uint64_t)j) {
            if (st->n_sol < 64)
                st->solutions[st->n_sol++] = m;
        }
    }

    /* Phase 2: 128-bit extension up to MED_K (54) */
    if (m < (uint64_t)(j + 1))
        return;
    u128 M128 = pow5_128[MED_K];
    u128 y128 = powmod128(2, m - (uint64_t)j, M128);
    while (j < MED_K) {
        y128 = (y128 & 1) ? ((y128 + M128) >> 1) : (y128 >> 1);
        j++;
        if (m < (uint64_t)j)
            return;
        u128 q = y128 % pow5_128[j];
        if (q > (pow5_128[j] >> 1))
            return;
        st->counts[j]++;
        if (j > st->max_depth) {
            st->max_depth = j;
            st->max_depth_r = m;
        }
        if ((uint64_t)j >= dm) {
            if (st->n_sol < 64)
                st->solutions[st->n_sol++] = m;
        }
    }

    /* Phase 3: 256-bit extension up to 105 */
    while (j < 105) {
        j++;
        if (!check_digit_u256(m, j))
            return;
        st->counts[j]++;
        if (j > st->max_depth) {
            st->max_depth = j;
            st->max_depth_r = m;
        }
        if ((uint64_t)j >= dm) {
            if (st->n_sol < 64)
                st->solutions[st->n_sol++] = m;
        }
    }
    st->unresolved++;
}

/* DFS over residue classes r mod P_j (with r <= N_LIMIT) at depth j <= CUTOFF_J.
 * Here y = 2^(r - j) mod 5^FAST_K. */
static void dfs(int j, uint64_t r, uint64_t y, Stats *st) {
    st->counts[j]++;
    if (j > st->max_depth) {
        st->max_depth = j;
        st->max_depth_r = r;
    }

    /* Check if r itself is a solution (for small r where d(r) == j) */
    if (r <= 100 && (uint64_t)j == num_digits_2m(r) && r >= (uint64_t)j) {
        /* Make sure we only record once (when j == d(r)) */
        if (st->n_sol < 64)
            st->solutions[st->n_sol++] = r;
    }

    if (j == CUTOFF_J) {
        /* P_j > N_LIMIT, so r is the unique representative in [1, N_LIMIT]. */
        extend_single(r, j, y, st);
        return;
    }

    uint64_t M64 = pow5_64[FAST_K];
    uint64_t y_base = (y & 1ULL) ? ((y + M64) >> 1) : (y >> 1); /* 2^(r - (j+1)) mod M64 */
    uint64_t pj = P_64[j];
    uint64_t mult = step_64[j];
    uint64_t mod_next = pow5_64[j + 1];
    uint64_t half_next = mod_next >> 1;

    uint64_t rc = r;
    uint64_t yc = y_base;
    for (int t = 0; t < 5; t++) {
        if (rc <= N_LIMIT) {
            if ((yc % mod_next) <= half_next) {
                dfs(j + 1, rc, yc, st);
            }
        }
        if (t < 4) {
            /* Avoid overflow in rc + pj */
            if (rc > N_LIMIT - pj)
                break;
            rc += pj;
            yc = (uint64_t)((u128)yc * mult % M64);
        }
    }
}

typedef struct {
    uint64_t r;
    uint64_t y;
} Node;
static Node *split_nodes = NULL;
static size_t n_split = 0, cap_split = 0;

static void collect_split(int j, uint64_t r, uint64_t y, int target_j, Stats *st) {
    st->counts[j]++;
    if (j > st->max_depth) {
        st->max_depth = j;
        st->max_depth_r = r;
    }
    if (r <= 100 && (uint64_t)j == num_digits_2m(r) && r >= (uint64_t)j) {
        if (st->n_sol < 64)
            st->solutions[st->n_sol++] = r;
    }
    if (j == target_j) {
        if (n_split == cap_split) {
            cap_split = cap_split ? cap_split * 2 : 4096;
            split_nodes = realloc(split_nodes, cap_split * sizeof(Node));
        }
        split_nodes[n_split++] = (Node){r, y};
        return;
    }
    uint64_t M64 = pow5_64[FAST_K];
    uint64_t y_base = (y & 1ULL) ? ((y + M64) >> 1) : (y >> 1);
    uint64_t pj = P_64[j];
    uint64_t mult = step_64[j];
    uint64_t mod_next = pow5_64[j + 1];
    uint64_t half_next = mod_next >> 1;

    uint64_t rc = r;
    uint64_t yc = y_base;
    for (int t = 0; t < 5; t++) {
        if (rc <= N_LIMIT) {
            if ((yc % mod_next) <= half_next) {
                collect_split(j + 1, rc, yc, target_j, st);
            }
        }
        if (t < 4) {
            if (rc > N_LIMIT - pj)
                break;
            rc += pj;
            yc = (uint64_t)((u128)yc * mult % M64);
        }
    }
}

/* Direct brute-force decimal verification for small N (e.g. N = 10^6) */
static void brute_force_verify(uint64_t N_bf) {
    /* Maintain decimal digits of 2^m */
    size_t cap = (size_t)(N_bf * 0.302) + 16;
    uint8_t *dig = calloc(cap, 1);
    dig[0] = 1;
    size_t len = 1;
    int max_trail = 0;
    printf("[Brute force check up to N = %" PRIu64 "]\n", N_bf);
    printf("  Solutions m <= %" PRIu64 ": ", N_bf);
    for (uint64_t m = 0; m <= N_bf; m++) {
        int all_ok = 1;
        int trail = 0;
        for (size_t i = 0; i < len; i++) {
            if (dig[i] <= 4) {
                if (all_ok)
                    trail++;
            } else {
                all_ok = 0;
                break;
            }
        }
        if (all_ok)
            printf("%" PRIu64 " ", m);
        if (m >= 1 && !all_ok && trail > max_trail)
            max_trail = trail;
        /* double */
        uint8_t carry = 0;
        for (size_t i = 0; i < len; i++) {
            uint8_t v = dig[i] * 2 + carry;
            if (v >= 10) {
                dig[i] = v - 10;
                carry = 1;
            } else {
                dig[i] = v;
                carry = 0;
            }
        }
        if (carry)
            dig[len++] = 1;
    }
    printf("\n  Max trailing <=4 digits (non-solutions, m >= 1): %d\n", max_trail);
    free(dig);
}

int main(int argc, char **argv) {
    if (argc < 2 || argc > 3 || !*argv[1] || strspn(argv[1], "0123456789") != strlen(argv[1])) {
        fprintf(stderr, "Usage: %s N [brute_force_N]\n", argv[0]);
        return 1;
    }
    N_LIMIT = strtoull(argv[1], NULL, 10);
    if (argc >= 3) {
        uint64_t nbf = strtoull(argv[2], NULL, 10);
        brute_force_verify(nbf);
    }

    /* Precompute powers of 5 and periods P_j = 4 * 5^(j-1) */
    pow5_64[0] = 1;
    for (int i = 1; i <= FAST_K; i++)
        pow5_64[i] = pow5_64[i - 1] * 5ULL;
    P_64[0] = 1;
    for (int j = 1; j <= FAST_K; j++)
        P_64[j] = 4ULL * pow5_64[j - 1];

    uint64_t M64 = pow5_64[FAST_K];
    for (int j = 1; j <= FAST_K; j++) {
        step_64[j] = powmod64(2, P_64[j], M64);
    }

    pow5_128[0] = 1;
    for (int i = 1; i <= MED_K; i++)
        pow5_128[i] = pow5_128[i - 1] * (u128)5;

    /* Find smallest j with P_j > N_LIMIT */
    CUTOFF_J = 1;
    while (CUTOFF_J < FAST_K && P_64[CUTOFF_J] <= N_LIMIT)
        CUTOFF_J++;
    if (P_64[CUTOFF_J] <= N_LIMIT) {
        fprintf(stderr, "N_LIMIT %" PRIu64 " exceeds 64-bit P_%d = %" PRIu64 "\n", N_LIMIT, FAST_K,
                P_64[FAST_K]);
        return 1;
    }

    double t0 = omp_get_wtime();
    Stats total;
    memset(&total, 0, sizeof(total));
    total.counts[0] = 1; /* root */

    int target_j = (SPLIT_DEPTH < CUTOFF_J) ? SPLIT_DEPTH : CUTOFF_J;

    /* Root children at depth 1: r = 1 (y = 2^0 = 1) and r = 2 (y = 2^1 = 2) */
    if (1 <= N_LIMIT)
        collect_split(1, 1, 1, target_j, &total);
    if (2 <= N_LIMIT)
        collect_split(1, 2, 2, target_j, &total);

    if (target_j < CUTOFF_J) {
        /* DFS counts the split level again, so reset its count first. */
        total.counts[target_j] = 0;

        int nthreads = omp_get_max_threads();
        Stats *tstats = calloc((size_t)nthreads, sizeof(Stats));

#pragma omp parallel
        {
            int tid = omp_get_thread_num();
            Stats *st = &tstats[tid];
#pragma omp for schedule(dynamic, 16)
            for (size_t i = 0; i < n_split; i++) {
                dfs(target_j, split_nodes[i].r, split_nodes[i].y, st);
            }
        }

        for (int t = 0; t < nthreads; t++) {
            for (int d = 0; d <= MAX_DEPTH; d++)
                total.counts[d] += tstats[t].counts[d];
            if (tstats[t].max_depth > total.max_depth) {
                total.max_depth = tstats[t].max_depth;
                total.max_depth_r = tstats[t].max_depth_r;
            }
            for (int k = 0; k < tstats[t].n_sol; k++) {
                if (total.n_sol < 64)
                    total.solutions[total.n_sol++] = tstats[t].solutions[k];
            }
            total.unresolved += tstats[t].unresolved;
        }
        free(tstats);
    } else {
        /* target_j == CUTOFF_J: extend each collected node directly */
        for (size_t i = 0; i < n_split; i++) {
            extend_single(split_nodes[i].r, CUTOFF_J, split_nodes[i].y, &total);
        }
    }

    double t1 = omp_get_wtime();

    /* Deduplicate and sort solutions */
    for (int i = 0; i < total.n_sol; i++) {
        for (int k = i + 1; k < total.n_sol; k++) {
            if (total.solutions[k] < total.solutions[i]) {
                uint64_t tmp = total.solutions[i];
                total.solutions[i] = total.solutions[k];
                total.solutions[k] = tmp;
            }
        }
    }

    printf("N = %" PRIu64 " (CUTOFF_J = %d, P_%d = %" PRIu64 ")\n", N_LIMIT, CUTOFF_J, CUTOFF_J,
           P_64[CUTOFF_J]);
    printf("solutions m >= 1 (m=0 checked directly: 2^0=1): ");
    for (int i = 0; i < total.n_sol; i++) {
        if (i == 0 || total.solutions[i] != total.solutions[i - 1])
            printf("%" PRIu64 " ", total.solutions[i]);
    }
    printf("\n");
    printf("unresolved chains past depth 105: %" PRIu64 "\n", total.unresolved);
    printf("deepest node: depth %d at r = %" PRIu64 "\n", total.max_depth, total.max_depth_r);
    printf("nodes per depth:\n");
    uint64_t tot_nodes = 0;
    for (int d = 0; d <= total.max_depth; d++) {
        printf("  depth %2d: %" PRIu64 "\n", d, total.counts[d]);
        tot_nodes += total.counts[d];
    }
    printf("total nodes %" PRIu64 ", time %.3f s, threads %d\n", tot_nodes, t1 - t0,
           omp_get_max_threads());

    free(split_nodes);
    return total.unresolved != 0;
}
