/* Exact max Pierce-expansion length P(n) = max_{1<=a<=n} P(n,a),
 * where P(n,a) = number of steps of x -> n mod x from a until 0.
 * Per fixed n, chain lengths are memoized: each x in [0,n) is visited
 * once, so cost is O(n) modular operations per n.
 * Output CSV: n,P(n),argmax_a
 * Usage: ./pierce N_START N_END [OUTFILE]  (appends; skips n already done)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int *memo;      /* chain length from x, -1 = unknown */
static int *stack;

/* iterative memoized chain length from x0 */
static int chain_len(int n, int x0) {
    int top = 0;
    int x = x0;
    while (x != 0 && memo[x] < 0) {
        stack[top++] = x;
        x = n % x;
    }
    int base = (x == 0) ? 0 : memo[x];
    while (top > 0) {
        int v = stack[--top];
        memo[v] = base + 1;
        base++;
    }
    return memo[x0];
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: pierce N_START N_END [OUT]\n"); return 1; }
    long n0 = atol(argv[1]), n1 = atol(argv[2]);
    FILE *out = stdout;
    if (argc >= 4) { out = fopen(argv[3], "a"); if (!out) { perror("fopen"); return 1; } }
    for (long n = n0; n <= n1; n++) {
        memo = malloc(n * sizeof(int));
        stack = malloc(n * sizeof(int));
        if (!memo || !stack) { fprintf(stderr, "oom at n=%ld\n", n); return 1; }
        for (long i = 0; i < n; i++) memo[i] = -1;
        memo[0] = 0;
        int best = 0, besta = 1;
        for (long a = 1; a <= n; a++) {
            int L = (a == n) ? 1 : chain_len((int)n, (int)a);
            if (L > best) { best = L; besta = (int)a; }
        }
        fprintf(out, "%ld,%d,%d\n", n, best, besta);
        if ((n & 0xFFF) == 0) fflush(out);
        free(memo); free(stack);
    }
    if (out != stdout) fclose(out);
    return 0;
}
