/* Independent verification of the claimed counterexample to Sun's 2-4-6-8
 * conjecture (OEIS A306477) at n = 896315812331399.
 *
 * Exact statement (OEIS A306477, Sun): every positive integer n equals
 *   C(w,2) + C(x,4) + C(y,6) + C(z,8)   with w,x,y,z >= 2.
 * Term value sets (duplicates removed):
 *   C(.,2): 1,3,6,10,... (no 0)   C(.,4): 0,1,5,15,...
 *   C(.,6): 0,1,7,28,...          C(.,8): 0,1,9,45,...
 * Method: enumerate all (v8,v6) value pairs; for each remainder R1,
 * scan all v4 values and test whether R2 = R1 - v4 is triangular,
 * i.e. 8*R2+1 is a perfect square (exact integer test, values < 2^53).
 * Exhaustive: no sampling, no heuristics.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

typedef struct { uint64_t v; uint32_t m; } Term;

static uint64_t binom_u64(uint32_t m, uint32_t k) {
    if (m < k) return 0;
    __uint128_t r = 1;
    for (uint32_t i = 0; i < k; i++) { r = r * (m - i) / (i + 1); }
    return (uint64_t)r;
}

/* build sorted list of DISTINCT values of C(m,k), m>=2, value<=vmax */
static int build(uint32_t k, uint64_t vmax, Term *out) {
    int cnt = 0; uint64_t prev = UINT64_MAX;
    for (uint32_t m = 2;; m++) {
        uint64_t v = binom_u64(m, k);
        if (v > vmax && m > k) break;
        if (v != prev) { out[cnt].v = v; out[cnt].m = m; cnt++; prev = v; }
        if (m > 100000) break;
    }
    return cnt;
}

static int is_triangular(uint64_t t, uint64_t *w_out) {
    /* t = C(w,2), w>=2  <=>  8t+1 perfect square s^2, w=(s+1)/2 */
    if (t < 1) return 0;
    uint64_t x = 8 * t + 1;
    uint64_t s = (uint64_t) sqrt((double) x);
    while ((s + 1) * (s + 1) <= x) s++;
    while (s * s > x) s--;
    if (s * s != x) return 0;
    *w_out = (s + 1) / 2;
    return *w_out >= 2;
}

int main(void) {
    const uint64_t N = 896315812331399ULL;
    static Term V8[4096], V6[8192], V4[65536];
    int n8 = build(8, N - 1, V8);
    int n6 = build(6, N - 1, V6);
    int n4 = build(4, N - 1, V4);
    printf("term lists: |V8|=%d (max m=%u, max v=%llu), |V6|=%d (max m=%u, max v=%llu), |V4|=%d (max m=%u, max v=%llu)\n",
           n8, V8[n8-1].m, (unsigned long long)V8[n8-1].v,
           n6, V6[n6-1].m, (unsigned long long)V6[n6-1].v,
           n4, V4[n4-1].m, (unsigned long long)V4[n4-1].v);

    FILE *log = fopen("enumeration_log.tsv", "w");
    fprintf(log, "v8\tm8\tv6\tm6\tR1=n-v8-v6\tv4_scanned\thit\n");

    uint64_t pairs = 0, triples = 0, hits = 0;
    struct timespec t0, t1; clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int i = 0; i < n8; i++) {
        for (int j = 0; j < n6; j++) {
            uint64_t s = V8[i].v + V6[j].v;
            if (s > N - 1) break;
            uint64_t R1 = N - s;
            uint64_t scanned = 0; int hit = 0;
            for (int l = 0; l < n4; l++) {
                if (V4[l].v > R1 - 1) break;
                scanned++; triples++;
                uint64_t w;
                if (is_triangular(R1 - V4[l].v, &w)) {
                    hit = 1; hits++;
                    printf("REPRESENTATION FOUND: n = C(%llu,2) + C(%u,4) + C(%u,6) + C(%u,8)\n",
                           (unsigned long long)w, V4[l].m, V6[j].m, V8[i].m);
                }
            }
            pairs++;
            fprintf(log, "%llu\t%u\t%llu\t%u\t%llu\t%llu\t%d\n",
                    (unsigned long long)V8[i].v, V8[i].m,
                    (unsigned long long)V6[j].v, V6[j].m,
                    (unsigned long long)R1, (unsigned long long)scanned, hit);
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double dt = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    fclose(log);
    printf("pairs (v8,v6) tested: %llu\n", (unsigned long long)pairs);
    printf("triples (v8,v6,v4) tested: %llu\n", (unsigned long long)triples);
    printf("representations found: %llu\n", (unsigned long long)hits);
    printf("wall time: %.2f s\n", dt);
    printf(hits ? "VERDICT: REFUTED (representation exists)\n"
                : "VERDICT: CONFIRMED (no representation; a(n)=0)\n");
    return 0;
}
