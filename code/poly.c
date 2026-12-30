#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifndef N
#define N 20
#endif
#define W (2 * N + 3)
#define H (N + 3)
#define IDX(x, y) (((y) + 1) * W + ((x) + N + 1))
#define MAXG 16
#define MAXH 8

static unsigned char occ[W * H];
static unsigned char seen[W * H];
static int rowcnt[H];
static long long cnt[N + 1][MAXG][MAXH];
static int n_cells = 0, bars = 0, rows = 0, edges = 0, squares = 0;
static const int nb[4] = {1, -1, W, -W};

static int squares_at(int p) {
    int s = 0;
    int dx[2] = {-1, 1}, dy[2] = {-W, W};
    for (int i = 0; i < 2; i++)
        for (int j = 0; j < 2; j++)
            if (occ[p + dx[i]] && occ[p + dy[j]] && occ[p + dx[i] + dy[j]]) s++;
    return s;
}

static void add(int p) {
    int y = p / W;
    int l = occ[p - 1], r = occ[p + 1];
    bars += 1 - l - r;
    if (rowcnt[y]++ == 0) rows++;
    for (int k = 0; k < 4; k++) edges += occ[p + nb[k]];
    squares += squares_at(p);
    occ[p] = 1;
    n_cells++;
}

static void del(int p) {
    int y = p / W;
    occ[p] = 0;
    n_cells--;
    squares -= squares_at(p);
    for (int k = 0; k < 4; k++) edges -= occ[p + nb[k]];
    if (--rowcnt[y] == 0) rows--;
    int l = occ[p - 1], r = occ[p + 1];
    bars -= 1 - l - r;
}

static void rec(int *untried, int nu) {
    int local[4 * N + 8];
    while (nu > 0) {
        int c = untried[--nu];
        add(c);
        int g = bars - rows;
        int h = 1 - n_cells + edges - squares;
        if (g < MAXG && h < MAXH) cnt[n_cells][g][h]++;
        if (n_cells < N) {
            memcpy(local, untried, nu * sizeof(int));
            int m = nu, marked[4], nm = 0;
            for (int k = 0; k < 4; k++) {
                int q = c + nb[k];
                if (!seen[q]) { seen[q] = 1; local[m++] = q; marked[nm++] = q; }
            }
            rec(local, m);
            for (int k = 0; k < nm; k++) seen[marked[k]] = 0;
        }
        del(c);
    }
}

int main(void) {
    memset(seen, 1, sizeof seen);
    for (int y = 0; y < N; y++)
        for (int x = -(N - 1); x <= N - 1; x++)
            if (y > 0 || x >= 0) seen[IDX(x, y)] = 0;
    int start = IDX(0, 0);
    seen[start] = 1;
    int u[1] = {start};
    rec(u, 1);
    for (int n = 1; n <= N; n++) {
        printf("%d", n);
        for (int g = 0; g < MAXG; g++)
            for (int h = 0; h < MAXH; h++)
                if (cnt[n][g][h]) printf(" %d:%d:%lld", g, h, cnt[n][g][h]);
        printf("\n");
        fflush(stdout);
    }
    return 0;
}
