#ifdef NDEBUG
#error This checker requires assertions
#endif
/* At most six corners. Inputs from check.py only. Requires GCC with BMI2. */
#include <assert.h>
#include <immintrin.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define rep(i, n) for (int i = 0; i < (n); i++)
#define N (1 << 24)
#define pop(x) __builtin_popcount(x)
typedef uint32_t U;
U local[8], middle[8], first[294];
signed char score[N], v[4096][4096], best[4096];
typedef struct {
  U a;
  uint16_t c[8];
} Data;
Data row[17][300000];
int n[17];
typedef struct {
  uint16_t yes, no;
} Condition;
Condition root[4096][17];
long long cnt = 0, chk = 0, pass = 0;
void setup(FILE *f) {
  assert(fread(local, 4, 8, f) == 8);
  assert(fread(middle, 4, 8, f) == 8);
  assert(fread(score, 1, N, f) == N);
  assert(fread(first, 4, 294, f) == 294);
  assert(fgetc(f) == EOF && !ferror(f));
  fclose(f);
  rep(i, N) if (score[i] >= 5) {
    assert(score[i] <= 16 && n[score[i]] < 300000);
    Data *r = &row[score[i]][n[score[i]]++];
    r->a = i;
    rep(j, 8) r->c[j] = _pext_u32(i, local[j]) << 6;
  }
  rep(c, 4096) {
    int mx = -32;
    rep(a, 4096) {
      U b = (c & 63) | ((c >> 6) << 18) | (a << 6);
      int s = score[b];
      v[c][a] = s;
      if (s > mx)
        mx = s;
    }
    best[c] = mx;
    rep(k, mx + 1) {
      U y = 4095, l = 4095;
      rep(a, 4096) if (v[c][a] >= k) {
        y &= a;
        l &= ~a;
      }
      root[c][k] = (Condition){y, l};
    }
  }
}
U masks[4096][4096];
int limit[4096];
/* Retain the masks maximal with the same singleton status. */
void dom() {
  rep(c, 4096) {
    rep(a, 4096) if (v[c][a] >= 0) {
      bool skip = false;
      rep(j, 12) if (!(a >> j & 1) && v[c][a ^ (1 << j)] > v[c][a]) {
        skip = true;
        break;
      }
      if (!skip)
        masks[c][limit[c]++] = a;
    }
  }
}
long long steps;
FILE *out;
U la, lb;
int search(int *cs, int d, int total, U yes, U no) {

  for (;;) {
    /* The best completions of each signed link must jointly score at least
     * total. */
    int h[8], caps[4];
    U y[8], z[8];
    int slack = d - total;
    rep(j, 8) {
      y[j] = _pext_u32(yes, middle[j]);
      z[j] = _pext_u32(no, middle[j]);
      int c = cs[j], m = -1;
      if ((y[j] | z[j]) == 0)
        m = best[c];
      else {
        rep(a, limit[c]) {
          U b = masks[c][a];
          if (y[j] & ~b)
            continue;
          int s = v[c][b] - pop(b & z[j]);
          if (s > m)
            m = s;
        }
      }
      if (m < 0)
        return 0;
      h[j] = m;
      if (j & 1) {
        int cap = h[j] + h[j - 1];
        if (cap > d)
          cap = d;
        slack += (caps[j / 2] = cap);
      }
    }
    if (slack < 0)
      return 0;
    /* A link can use at most the global slack and its opposite can supply at
     * most h[j^1]. */
    U oldy = yes, oldn = no;
    rep(j, 8) {
      int need = caps[j / 2] - slack - h[j ^ 1];
      if (need < 0)
        need = 0;
      int c = cs[j];
      U Y = 4095, Z = 4095;
      if ((y[j] | z[j]) == 0) {
        Y = root[c][need].yes;
        Z = root[c][need].no;
      } else {
        rep(a, limit[c]) {
          U b = masks[c][a];
          if (y[j] & ~b)
            continue;
          int s = v[c][b] - pop(b & z[j]);
          if (s < need)
            continue;
          if (s == need)
            Y &= b & ~z[j];
          else
            Y = 0;
          Z &= ~b;
        }
      }
      yes |= _pdep_u32(Y, middle[j]);
      no |= _pdep_u32(Z, middle[j]);
      if (yes & no)
        return 0;
    }
    if (yes != oldy || no != oldn)
      continue;

    /* Emit every surviving complete triple set for the corner stage. */
    if ((yes | no) == 0xffffffff) {
      steps++;
      fprintf(out, "%u %u %u\n", la, lb, yes);
      return 1;
    }
    U b = 1u << __builtin_ctz(~(yes | no));
    int p = search(cs, d, total, yes | b, no);
    int q = search(cs, d, total, yes, no | b);
    return p || q;
  }
}
int main(int argc, char **argv) {
  assert(argc == 3);
  out = fopen(argv[2], "w");
  assert(out);
  FILE *f = fopen(argv[1], "rb");
  assert(f);
  setup(f);
  dom();
  int total = 3 * 37;
  rep(h, 294) {
    U a = first[h];
    int sx = score[a], u[8];
    rep(i, 8) u[i] = _pext_u32(a, local[i]);
    for (int sy = (total + 4) / 5 - sx; sy <= sx; sy++)
      rep(j, n[sy]) {
        int d = sx + sy, slack = d - total, m = 32, cs[8], b = 0;
        Data *r = &row[sy][j];
        cnt++;
        rep(i, 8) {
          int c = u[i] | r->c[i];
          cs[i] = c;
          int w = best[c];
          if (w < m)
            m = w;
          if (i & 1)
            slack += b + w > d ? d : b + w;
          else
            b = w;
        }
        if (slack < 0 || m < 0)
          continue;
        chk++;
        la = a;
        lb = r->a;
        if (search(cs, d, total, 0, 0)) {
          pass++;
        }
      }
  }
  assert(cnt == 76726887 && chk == 66314195 && pass == 12248 && steps == 110759);
  assert(!ferror(out));
  assert(fclose(out) == 0);
  printf("Opposite pairs %lld, passing initial screen %lld, surviving %lld, "
         "configurations %lld\n",
         cnt, chk, pass, steps);
}
