#ifdef NDEBUG
#error This checker requires assertions
#endif
/* At least seven corners. Inputs from check.py only. Requires GCC with BMI2. */
#include <assert.h>
#include <immintrin.h>
#include <limits.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define rep(i, a) for (int i = 0; i < (a); i++)
#define each(i, a)                                                             \
  for (int it##i = (a), i; it##i && (i = __builtin_ctz(it##i), 1);             \
       it##i &= it##i - 1)
typedef unsigned long long U;
typedef __uint128_t M;
#define pop(x) (__builtin_popcountll(x) + __builtin_popcountll((x) >> 64))
#define bits(x) ((M)1 << (x))
M links[10], w3[1024], w6[1024], opts[10][1500];
unsigned u[10][1512];
int off[10];
static inline unsigned pack(M x, int i) {
  return _pext_u64((U)x, (U)links[i]) |
         (_pext_u64((U)(x >> 64), (U)(links[i] >> 64)) << off[i]);
}
int indexv[65537], n[10], row[11], target;
unsigned allowed[1030378];
int position[10][25];
void setup(FILE *f) {
  assert(fread(position, 4, 250, f) == 250);
  assert(fread(indexv, 4, 65537, f) == 65537);
  assert(fread(allowed, 4, 1030378, f) == 1030378);
  rep(i, 10) {
    rep(j, 25) {
      assert(position[i][j] >= 0 && position[i][j] < 90);
      links[i] |= bits(position[i][j]);
    }
    assert(pop(links[i]) == 25);
  }
  assert(indexv[0] == 0 && indexv[65536] == 1030378);
  rep(i, 65536)
      assert(indexv[i + 1] > indexv[i] && indexv[i + 1] - indexv[i] <= 1500);
  rep(t, 1030378) assert(allowed[t] < (1u << 25));
  rep(active, 1024) {
    M once = 0, twice = 0, thrice = 0;
    each(i, active) {
      M t = links[i];
      thrice |= twice & t;
      twice |= once & t;
      once |= t;
    }
    w3[active] = twice & ~thrice;
    w6[active] = once & ~twice;
  }
}
int search(int active, M live) {

  M a = w3[active], b = w6[active];
  int avail = pop(live) - target;
  if (avail < 0)
    return 0;
  if (!active) {

    return 1;
  }
  /* Charge each possible deletion across the active links that see it. */
  int lim = 6 * avail;
  int besti = -1, bestn = 1000000, low[10], cost[10][1500];
  each(i, active) {
    int v = INT_MAX;

    const unsigned *o = u[i];
    unsigned A = pack(a & live, i), B = pack(b & live, i), L = pack(live, i);
    rep(j, n[i]) {
      unsigned e = o[j];
      int c = 2 * __builtin_popcount(e & L) + __builtin_popcount(A & e) +
              4 * __builtin_popcount(B & e);
      cost[i][j] = c;
      v = v < c ? v : c;
    }
    if ((lim -= v) < 0)
      return 0;
    low[i] = v;
  }
  /* Propagate exclusions common to all affordable choices. */
  M kill = 0;
  each(i, active) {
    M k = live;
    int m = 0;
    rep(j, n[i]) if (cost[i][j] <= lim + low[i]) {
      m++;
      k &= opts[i][j];
    }
    kill |= k;
    if (m < bestn) {
      bestn = m;
      besti = i;
    }
  }
  if (kill)
    return search(active, live & ~kill);
  const M *o = opts[besti];
  M todo[1500];
  int used = 0;
  rep(j, n[besti]) if (cost[besti][j] <= lim + low[besti]) {
    M x = o[j] & live;
    /* Do not revisit subsets of an already searched branch. */
    bool skip = false;
    rep(k, used) if (!(todo[k] & ~x)) {
      skip = true;
      break;
    }
    if (!skip) {
      todo[used++] = x;
      if (search(active ^ (1 << besti), live ^ x))
        return 1;
    }
  }
  return 0;
}
int test(int N, M live) {
  target = N - row[10];

  rep(i, 10) {
    assert(row[i] >= 0 && row[i] < 65536);
    off[i] = __builtin_popcountll((U)links[i]);
    int j = indexv[row[i]], e = indexv[row[i] + 1];
    n[i] = e - j;
    assert(n[i] <= 1500);
    M k = links[i];
    for (int t = j; t < e; t++) {
      M excluded = links[i];
      unsigned w = allowed[t];
      while (w) {
        excluded ^= bits(position[i][__builtin_ctz(w)]);
        w &= w - 1;
      }
      k &= excluded;
      opts[i][t - j] = excluded;
      u[i][t - j] = pack(excluded, i);
    }
    live &= ~k;
  }
  return search(1023, live);
}
int main(int argc, char **argv) {
  assert(argc == 2);
  FILE *f = fopen(argv[1], "rb");
  assert(f);
  setup(f);
  unsigned control[3];
  assert(fread(row, 4, 11, f) == 11 && fread(control, 4, 3, f) == 3);
  M witness = (M)control[0] | ((M)control[1] << 32) | ((M)control[2] << 64);
  assert(pop(witness) + row[10] == 42);
  assert(test(42, witness));
  puts("Edel survives with all 42 labels");
  fflush(stdout);
  int counts[21] = {0};
  rep(j, 347250) {
    assert(fread(row, 4, 11, f) == 11);
    assert(row[10] >= 7 && row[10] <= 20);
    counts[row[10]]++;
    if (test(43, bits(90) - 1)) {
      fprintf(stderr, "Unresolved row %d\n", j);
      return EXIT_FAILURE;
    }
  }
  assert(fgetc(f) == EOF && !ferror(f));
  fclose(f);
  for (int k = 7; k <= 20; k++)
    printf("Corners %d checked %d\n", k, counts[k]);
}
