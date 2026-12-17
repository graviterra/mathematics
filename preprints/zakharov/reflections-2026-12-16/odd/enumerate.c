/* Read link and cycle masks from project.py, then enumerate odd cube lifts. */
#include <assert.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#ifdef __BMI2__
#include <immintrin.h>
#endif
typedef uint32_t Mask;
enum { FULL = 4095, N = 531441 };
static unsigned char loss[3][N];
static Mask links[8][12], space[8], cycle[20], cap[3][100];
static int tq[8], inc[32][3], digit[8][4096], nc[3], powers[12], ternary[4096];
static int card(Mask a) { return __builtin_popcount(a); }
static int bit(Mask a) { return __builtin_ctz(a); }
static Mask local(int j, Mask x) {
#ifdef __BMI2__
  return _pext_u32(x, space[j]);
#else
  Mask out = 0, k = 1;
  for (Mask m = space[j]; m; m &= m - 1, k <<= 1)
    if (x & (m & -m))
      out |= k;
  return out;
#endif
}
static int permit(Mask a, Mask b, int q) {
  int diff[20], count = 0;
  Mask list[20];
  for (int j = 0; j < 20; ++j)
    if ((a & cycle[j]) == cycle[j]) {
      list[count] = cycle[j];
      diff[count++] = card(cycle[j] & b);
    }
  for (int j = 0; j < nc[q]; ++j) {
    int tight = 0, pass = 1;
    for (int i = 0; i < count; ++i) {
      int t = card(list[i] & cap[q][j]) - diff[i];
      if (t < 0 || (!t && q)) {
        pass = 0;
        break;
      }
      if (!t)
        tight |= card(list[i]) == 3 ? 1 : 2;
    }
    if (pass && tight != 3)
      return 1;
  }
  return 0;
}
static Mask read_num(void) {
  Mask u;
  if (scanf("%" SCNu32, &u) != 1)
    exit(2);
  return u;
}
static void prepare(void) {
  int used[32] = {0};
  for (int k = 0; k < 12; ++k)
    powers[k] = k ? 3 * powers[k - 1] : 1;
  for (int i = 1; i <= FULL; ++i)
    ternary[i] = ternary[i & (i - 1)] + powers[bit(i)];
  for (int j = 0; j < 8; ++j) {
    for (int k = 0; k < 12; ++k) {
      int v = read_num();
      assert(v >= 0 && v < 32 && used[v] < 3);
      inc[v][used[v]++] = j;
      links[j][k] = 1u << v;
      space[j] |= links[j][k];
    }
    assert(card(space[j]) == 12);
    for (int k = 0; k < 12; k++)
      digit[j][local(j, links[j][k])] = powers[k];
    for (int m = 1; m <= FULL; m++)
      digit[j][m] = digit[j][m & -m] + digit[j][m & (m - 1)];
  }
  for (int k = 0; k < 32; ++k)
    assert(used[k] == 3);
  for (int j = 0; j < 20; ++j) {
    cycle[j] = read_num();
    assert(cycle[j] <= FULL);
  }
  for (int q = 0; q < 3; ++q) {
    nc[q] = read_num();
    assert(nc[q] > 0 && nc[q] <= 100);
    for (int i = 0; i < nc[q]; ++i) {
      cap[q][i] = read_num();
      assert(cap[q][i] <= FULL);
    }
    for (Mask a = 0; a <= FULL; ++a)
      for (Mask b = a;; b = (b - 1) & a) {
        int index = ternary[a] + ternary[b], best = 0;
        if (!permit(a, b, q)) {
          best = 30;
          for (Mask m = a ^ b; m; m &= m - 1) {
            int cost = 1 + loss[q][index - powers[bit(m)]];
            if (cost < best)
              best = cost;
          }
        }
        loss[q][index] = best;
        if (!b)
          break;
      }
  }
}
typedef struct {
  Mask single, twice;
} Ban;
static Ban banned[8][4096];
static uint64_t da, sa, leaves, hits;
static int need;
static int idx(int j, Mask a) { return digit[j][local(j, a)]; }
static void table(int j) {
  int q = tq[j];
  for (Mask i = 0; i <= FULL; i++) {
    Mask x = 0;
    for (Mask t = i; t; t &= t - 1)
      x |= links[j][bit(t)];
    Ban a = {0, 0};
    int base = 2 * ternary[i];
    for (Mask t = FULL ^ i; t; t &= t - 1) {
      int k = bit(t);
      if (loss[q][base + powers[k]])
        a.single |= links[j][k];
      if (loss[q][base + 2 * powers[k]])
        a.twice |= links[j][k];
    }
    banned[j][local(j, x)] = a;
  }
}
static void drop(Mask d, Mask a, Mask optional, int budget) {
  Mask branch = 0;
  int most = 50, total = 0;
  for (int j = 0; j < 8; j++) {
    int r = loss[tq[j]][idx(j, a) + idx(j, d)];
    if (!r)
      continue;
    Mask opt = space[j] & optional;
    total += r;
    if (r > budget || card(opt) < r || total > 3 * budget)
      return;
    if (card(opt) - r < most) {
      branch = opt;
      most = card(opt) - r;
    }
  }
  if (!budget) {
    printf("%010" PRIx64 " %010" PRIx64 "\n", da | d, sa | (a ^ d));
    hits++;
    return;
  }
  if (!branch)
    branch = optional;
  while (branch && card(optional) >= budget) {
    Mask b = branch & -branch;
    branch ^= b;
    optional ^= b;
    drop(d, a ^ b, optional, budget - 1);
  }
}
static void grow(Mask d, Mask candidates, Mask a, int todo) {
  int budget = card(a) - need;
  if (budget < 0)
    return;
  if (!todo) {
    leaves++;
    drop(d, a, a ^ d, budget);
    return;
  }
  while (card(candidates) >= todo) {
    Mask t = candidates & -candidates;
    candidates ^= t;
    Mask x = d | t;
    int *js = inc[bit(t)];
    Ban p = banned[js[0]][local(js[0], x)], q = banned[js[1]][local(js[1], x)],
        r = banned[js[2]][local(js[2], x)];
    grow(x, candidates & ~(p.twice | q.twice | r.twice),
         a & ~(p.single | q.single | r.single), todo - 1);
  }
}
int main(int argc, char **argv) {
  if (argc != 2 && argc != 3)
    return 2;
  int k = atoi(argv[1]);
  int target = argc == 2 ? 43 : atoi(argv[2]);
  assert(target == 42 || target == 43);
  assert(k >= target - 40 && k <= 21);
  prepare();
  int u[6][2] = {{2, 2}, {2, 1}, {2, 0}, {1, 1}, {1, 0}, {0, 0}};
  for (int i = 0; i < 6; ++i)
    for (int j = i; j < 6; ++j)
      for (int m = j; m < 6; ++m)
        for (int n = m; n < 6; ++n) {
          int pattern[4] = {i, j, m, n};
          int doubles = k;
          need = target - k;
          da = sa = 0;
          for (int s = 0; s < 8; s++) {
            int q = tq[s] = u[pattern[s / 2]][s % 2];
            if (q == 2) {
              --doubles;
              da |= UINT64_C(1) << (32 + s);
            }
            if (q == 1)
              sa |= UINT64_C(1) << (32 + s);
            need -= (q > 0);
          }
          if (doubles < 0 || need > 32)
            continue;
          for (int s = 0; s < 8; s++)
            table(s);
          grow(0, UINT32_MAX, UINT32_MAX, doubles);
          fprintf(stderr, "%d%d%d%d %" PRIu64 " %" PRIu64 "\n", i, j, m, n,
                  leaves, hits);
          fflush(stdout);
        }
}
