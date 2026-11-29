/*
 * Counterexample search for Sun's Conjecture 1.7 (prime + Pell + 2*Pell).
 *
 * Conjecture (Z.-W. Sun, Jan 10 2009; arXiv:0901.3075v3, Conj. 1.7):
 *   Every integer n > 5 can be written as n = p + P_s + 2*P_t with p an odd
 *   prime and s,t POSITIVE integers (P_0 = 0, P_1 = 1, P_{k+1} = 2 P_k + P_{k-1}).
 * Verified for all n <= 5*10^13 by D. S. McNeil (no counterexample).
 * Sun (Mar 10 2009, Poonen-style heuristic) predicted infinitely many
 *   n = 120 (mod 210) are NOT of this form.  This program searches exactly
 *   that class, starting strictly above the verified bound 5*10^13.
 *
 * Usage: ./search START COUNT LOGFILE [FAILFILE]
 *   checks COUNT values n = START, START+210, START+420, ...
 *   appends a checkpoint line to LOGFILE every 1,000,000 values and at exit.
 *   Any n with no representation is written (with a marker) to FAILFILE
 *   and to stdout.
 *
 * Primality: trial division by primes < 100, then deterministic
 * Miller-Rabin for < 2^64 (Jaeschke/Sinclair base set), __int128 mulmod.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <time.h>

typedef unsigned __int128 u128;

static uint64_t mulmod(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)((u128)a * b % m);
}
static uint64_t powmod(uint64_t a, uint64_t d, uint64_t m) {
    uint64_t r = 1;
    while (d) {
        if (d & 1) r = mulmod(r, a, m);
        a = mulmod(a, a, m);
        d >>= 1;
    }
    return r;
}
static int is_prime(uint64_t n) {
    if (n < 2) return 0;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n % small[i] == 0) return n == small[i];
    }
    uint64_t d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; s++; }
    /* deterministic for n < 2^64 */
    static const uint64_t bases[] = {2ULL, 325ULL, 9375ULL, 28178ULL,
                                     450775ULL, 9780504ULL, 1795265022ULL};
    for (int i = 0; i < 7; i++) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        int comp = 1;
        for (int r = 1; r < s; r++) {
            x = mulmod(x, x, n);
            if (x == n - 1) { comp = 0; break; }
        }
        if (comp) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 4) {
        fprintf(stderr, "usage: %s START COUNT LOGFILE [FAILFILE]\n", argv[0]);
        return 2;
    }
    uint64_t start = strtoull(argv[1], NULL, 10);
    uint64_t count = strtoull(argv[2], NULL, 10);
    const char *logpath = argv[3];
    const char *failpath = (argc > 4) ? argv[4] : "failures.txt";

    /* Pell numbers P_1.. while < start + 210*count (max n) */
    uint64_t maxn = start + 210 * (count - 1);
    uint64_t pell[64]; int np = 0;
    {
        uint64_t a = 1, b = 2; /* P_1, P_2 */
        pell[np++] = a;
        while (b < maxn && np < 63) {
            pell[np++] = b;
            uint64_t c = 2 * b + a;
            a = b; b = c;
        }
    }
    /* distinct sums v = P_s + 2 P_t, s,t >= 1 (distinct by Hou/Sun Thm 1.9) */
    static uint64_t v[64 * 64]; int nv = 0;
    for (int s = 0; s < np; s++)
        for (int t = 0; t < np; t++) {
            __uint128_t val = (u128)pell[s] + 2 * (u128)pell[t];
            if (val < maxn) v[nv++] = (uint64_t)val;
        }
    /* sort v ascending (insertion sort, nv ~ 1600) */
    for (int i = 1; i < nv; i++) {
        uint64_t x = v[i]; int j = i - 1;
        while (j >= 0 && v[j] > x) { v[j + 1] = v[j]; j--; }
        v[j + 1] = x;
    }
    fprintf(stderr, "Pell count=%d, pair-sum count=%d, maxn=%llu\n",
            np, nv, (unsigned long long)maxn);

    FILE *log = fopen(logpath, "a");
    FILE *fail = fopen(failpath, "a");
    if (!log || !fail) { perror("open"); return 2; }

    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    uint64_t checked = 0, found_fail = 0;
    for (uint64_t i = 0; i < count; i++) {
        uint64_t n = start + 210 * i;
        int ok = 0;
        for (int j = 0; j < nv; j++) {
            if (v[j] > n - 3) break;      /* need p = n - v >= 3 */
            uint64_t m = n - v[j];
            if ((m & 1) == 0) continue;   /* p must be an odd prime */
            if (is_prime(m)) { ok = 1; break; }
        }
        checked++;
        if (!ok) {
            found_fail++;
            fprintf(fail, "COUNTEREXAMPLE_CANDIDATE n=%llu\n",
                    (unsigned long long)n);
            fflush(fail);
            printf("COUNTEREXAMPLE_CANDIDATE n=%llu\n",
                   (unsigned long long)n);
            fflush(stdout);
        }
        if (checked % 1000000ULL == 0) {
            clock_gettime(CLOCK_MONOTONIC, &t1);
            double el = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
            fprintf(log, "checkpoint checked=%llu last_n=%llu failures=%llu elapsed_s=%.1f rate_per_s=%.0f\n",
                    (unsigned long long)checked, (unsigned long long)n,
                    (unsigned long long)found_fail, el, checked / el);
            fflush(log);
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double el = (t1.tv_sec - t0.tv_sec) + 1e-9 * (t1.tv_nsec - t0.tv_nsec);
    fprintf(log, "DONE checked=%llu last_n=%llu failures=%llu elapsed_s=%.1f rate_per_s=%.0f\n",
            (unsigned long long)checked,
            (unsigned long long)(start + 210 * (count - 1)),
            (unsigned long long)found_fail, el, checked / el);
    fclose(log); fclose(fail);
    printf("DONE checked=%llu failures=%llu elapsed_s=%.1f rate=%.0f/s\n",
           (unsigned long long)checked, (unsigned long long)found_fail,
           el, checked / el);
    return 0;
}
