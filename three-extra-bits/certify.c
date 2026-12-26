/* dIHlHIb
 * Untrusted writer of the preorder certificates read by lean/Replay.lean.
 * All positions are absolute. Cut t enters position t, for 1 <= t <= B.
 */
#include <stdio.h>
#include <stdlib.h>

enum { N = 44 };
static int k, B, n, left[N], right[N];
static long nodes, leaves;

/* Find an ordered list of n+1 cuts, adding each new cut outside the
 * current interval with an exclusion reaching across that interval.
 *
 * f[a][b] is the largest clique with extrema a and b (0 if impossible).
 * lo[a][b] maximizes f[i][b] over i in [a,b], and hi[a][b] maximizes
 * f[a][j] over j in [a,b]. If a reaches b, a can be added to ANY
 * clique ending at b and starting after a. Otherwise b must reach a.
 * This also covers the two budget tests using cuts from the tails.
 */
static int conflict(int *cuts) {
    int f[N][N], lo[N][N], hi[N][N];
    for (int a = 1; a <= B; ++a) {
        f[a][a] = 1;
        lo[a][a] = hi[a][a] = a;
    }
    for (int d = 1; d < B; ++d) {
        for (int a = 1, b = d+1; b <= B; ++a, ++b) {
            int i = lo[a+1][b], j = hi[a][b-1];
            int v = b <= right[a] ? 1 + f[i][b] :
                    left[b] < a   ? 1 + f[a][j] : 0;
            if (v > n) {
                for (int r = n; r > 0; --r) {
                    if (b <= right[a]) {
                        cuts[r] = a;
                        a = lo[a+1][b];
                    } else {
                        cuts[r] = b;
                        b = hi[a][b-1];
                    }
                }
                cuts[0] = a;
                return 1;
            }
            f[a][b] = v;
            lo[a][b] = v > f[i][b] ? a : i;
            hi[a][b] = v > f[a][j] ? b : j;
        }
    }
    return 0;
}

/* Choose a question. The checker does not have to reproduce this policy
 * or assume a joint witness for the two ends of a stored interval. */
static int question(int *p, int *q) {
    for (int gap = 2*k+2; gap >= 2; --gap) {
        for (int x = k; x+gap <= B-k; ++x) {
            int y = x+gap, t = x+1;
            while (t <= y && (left[t] > x-k || right[t] < y+k)) ++t;
            if (t > y) {
                *p = x;
                *q = y;
                return 1;
            }
        }
    }
    return 0;
}

static void visit(void) {
    int cuts[N], x, y;
    if (conflict(cuts)) {
        ++leaves;
        putchar(48);
        for (int i = 0; i <= n; ++i) putchar(48 + cuts[i]);
        return;
    }
    if (!question(&x, &y)) {
        fprintf(stderr, "Unclosed branch at k=%d\n", k);
        exit(1);
    }
    ++nodes;
    putchar(48+x);
    putchar(48+y);
    for (int t = x+1; t <= y; ++t) {
        int l = left[t], r = right[t];
        if (x-k < l) left[t] = x-k;
        if (y+k > r) right[t] = y+k;
        visit();
        left[t] = l;
        right[t] = r;
    }
}

int main(int argc, char **argv) {
    const int bounds[] = {28,29,32,34,36,38,40,43};
    if (argc != 2) return 1;
    char *end;
    long arg = strtol(argv[1], &end, 10);
    if (*end || arg < 5 || arg > 12) return 1;
    k = (int)arg;
    B = bounds[k-5];
    n = k+3;
    for (int t = 1; t <= B; ++t) {
        left[t] = t > k ? t-1-k : 0;
        right[t] = t+k;
    }
    visit();
    fprintf(stderr, "k=%d  %ld splits  %ld leaves\n", k, nodes, leaves);
    return fflush(stdout) || ferror(stdout);
}
