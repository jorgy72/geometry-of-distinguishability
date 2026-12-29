// Exact weight intake, 448-bit recurrence and last-step tables.
// Compiled as part of screening.cpp on 64-bit little-endian Linux.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <gmpxx.h>
#include <limits>
using namespace std;
using Z = mpz_class;
using I = int64_t;
using Wide = __int128;
using U = unsigned __int128;
using L = mp_limb_t;
constexpr int P = 448, F = 48, W = 80, H = 1024;
constexpr int radix = 13, m = (P + 5 + radix - 1) / radix, d = 1 << radix,
              n = P / 64;
constexpr I Q = I(1) << F;
constexpr Wide q2 = Wide(Q) * Q, tol = 4096 * Wide(Q);
const Z S = Z(1) << P, G = Z(1) << H;
static_assert(GMP_NUMB_BITS == 64 && GMP_NAIL_BITS == 0 && P % 64 == 0);
static_assert(sizeof(L) == 8 && sizeof(long) == 8 && sizeof(Wide) == 16 &&
              (-Wide(5) >> 1) == -3);
static_assert(endian::native == endian::little && sizeof(double) == 8 &&
              numeric_limits<double>::is_iec559);
unsigned serial, seed;
int blk = -1, tick = -1, cas = -1, pr = -1;
void test(bool ok, const char *text) {
  if (!ok) {
    fprintf(stderr, "failed at %u %d %d %d %d: %s\n", seed, blk, tick, cas, pr,
            text);
    exit(2);
  }
}
template <class T> void readin(T &a) {
  test(fread(&a, 1, sizeof a, stdin) == sizeof a, "input");
}
Z parameter() {
  double v;
  readin(v);
  test(isfinite(v), "finite");
  mpq_class f(v);
  f *= Z(1) << W;
  test(f.get_den() == 1, "80-bit representation");
  return f.get_num();
}
Z ceilshift(const Z &a, int p) { return -((-a) >> p); }
struct Interval {
  Z lo, hi;
};
Interval product(const Interval &a, const Interval &b) {
  return {(a.lo * b.lo) >> H, min(G, ceilshift(a.hi * b.hi, H))};
}
// Precompute exp(-2 x) for the individual base-8192 digits of |x|.
// At x=2^-P, the alternating series through the quadratic term is
// an upper bound, and omitting at most 2/S^3 gives a lower bound.
// Since H<=3P-1, one 2^-H unit suffices there. Every product below
// is rounded outwards. No upper bound needs to exceed one.
struct Fixed {
  L a[n];
};
static Fixed grid[m][d];
static I coarse[4][d];
void setup() {
  static_assert(H >= 2 * P && H <= 3 * P - 1 && 4 * radix >= F + 4);
  Z hi = G - ((G >> P) * 2) + ((G >> (2 * P)) * 2);
  Interval w{hi - 1, hi};
  for (int u = 0; u < m; u++) {
    Interval part[radix];
    for (int k = 0; k < radix; k++) {
      part[k] = w;
      w = product(w, w);
    }
    static Interval v[d];
    v[0] = {G, G};
    for (int j = 1; j < d; j++) {
      v[j] = product(v[j & (j - 1)], part[countr_zero(unsigned(j))]);
      Z a = v[j].lo >> (H - P), b = ceilshift(v[j].hi, H - P);
      test(0 <= a && a < S && a <= b && b - a <= 2, "fine grid enclosure");
      size_t nb = 0;
      mpz_export(grid[u][j].a, &nb, -1, 8, 0, 0, a.get_mpz_t());
      test(nb <= n, "export range");
    }
  }
  // Small table starts with x=2^-48 obtained by squaring.
  w = {hi - 1, hi};
  for (int k = 0; k < P - F; k++)
    w = product(w, w);
  for (int u = 0; u < 4; u++) {
    Interval part[radix];
    for (int k = 0; k < radix; k++) {
      part[k] = w;
      w = product(w, w);
    }
    static Interval v[d];
    v[0] = {G, G};
    for (int j = 0; j < d; j++) {
      if (j)
        v[j] = product(v[j & (j - 1)], part[countr_zero(unsigned(j))]);
      Z a = v[j].lo >> (H - F), b = ceilshift(v[j].hi, H - F);
      test(0 <= a && a <= Q && a <= b && b - a <= 2, "coarse grid enclosure");
      coarse[u][j] = a.get_si();
    }
  }
  // Radius after the cue and 96 subsequent inputs. Fine activation
  // error <= 2*(2*m+m-1)+1, plus 1 unit for preactivation floor.
  static_assert(2 * (3 * m - 1) + 2 <= 256);
  Z e = 0;
  for (int i = 0; i < 97; i++)
    e = e * 12 + 256;
  test(e < (S >> F), "initial error for last-step evaluation");
}
// The four digit absolute range in Q units ends at 16.
// For |x|>=16, 1-tanh(|x|) <= 2 exp(-32) < 8/Q.
// See the independent Taylor lower bound in check_saturation().
inline I last_tanh(I x) {
  uint64_t a = uint64_t(x < 0 ? -x : x);
  if (a >= uint64_t(Q) * 16)
    return x < 0 ? -Q : Q;
  U v = coarse[0][a & (d - 1)];
  v = (v * coarse[1][(a >> radix) & (d - 1)]) >> F;
  v = (v * coarse[2][(a >> (radix * 2)) & (d - 1)]) >> F;
  v = (v * coarse[3][a >> (radix * 3)]) >> F;
  I b = I(((Q - v) << F) / (Q + v));
  return x < 0 ? -b : b;
}
void check_saturation() {
  Z u = 1, fact = 1;
  // e^32 > sum through degree 80 > Q/4
  for (int j = 1; j <= 80; j++) {
    fact *= j;
    u = u * j + (Z(1) << (5 * j));
  }
  test(u * 4 > fact * Q, "saturation");
}
inline void activation(Z &x, Z &out, Z &tmp) {
  // |x| < 32*S. Every digit contributes a factor in [0,1]
  // enclosed with width at most 2/S. Multiplication floors cost
  // one unit each. The final quotient has slope at most two.
  if (x == 0) {
    out = 0;
    return;
  }
  L digits[n + 2] = {};
  int size = mpz_size(x.get_mpz_t());
  test(size <= n + 1, "preactivation size");
  memcpy(digits, mpz_limbs_read(x.get_mpz_t()), size * sizeof(L));
  test(digits[n] < 32, "preactivation range");
  L a[n * 2], b[n * 2];
  L *cur = a, *next = b;
  bool first = true;
  for (int i = 0; i < m; i++) {
    int o = (i * radix) / 64, k = (i * radix) % 64;
    L j = digits[o] >> k;
    if (k > 64 - radix)
      j |= digits[o + 1] << (64 - k);
    j &= d - 1;
    if (!j)
      continue;
    if (first) {
      memcpy(cur + n, grid[i][j].a, n * sizeof(L));
      first = false;
    } else {
      mpn_mul_n(next, cur + n, grid[i][j].a, n);
      swap(cur, next);
    }
  }
  test(!first, "zero input");
  auto *z = tmp.get_mpz_t();
  memcpy(mpz_limbs_write(z, n), cur + n, n * sizeof(L));
  mpz_limbs_finish(z, n);
  out = (S - tmp) << P;
  tmp += S;
  mpz_tdiv_q(out.get_mpz_t(), out.get_mpz_t(), z);
  if (x < 0)
    mpz_neg(out.get_mpz_t(), out.get_mpz_t());
}
struct Model {
  Z w[32][32], e[4][32], b[32], o[32][2], r[2];
  I wf[32][32], of[32][2], rf[2], bf[2][32];
  Z bias[2][4][32];
  void load() {
    for (auto &v : w)
      for (auto &a : v)
        a = parameter();
    for (auto &v : e)
      for (auto &a : v)
        a = parameter();
    for (auto &a : b)
      a = parameter();
    for (auto &v : o)
      for (auto &a : v)
        a = parameter();
    for (auto &a : r)
      a = parameter();
    auto down = [](const Z &v) -> I {
      Z t = v >> (W - F);
      test(t.fits_slong_p(), "coefficient");
      return t.get_si();
    };
    for (int i = 0; i < 32; i++) {
      Z sum = 0;
      for (int k = 0; k < 32; k++) {
        sum += abs(w[k][i]);
        wf[k][i] = down(w[k][i]);
        test(abs(Wide(wf[k][i])) < 2 * Q, "weight bound");
      }
      test(sum < (Z(12) << W), "recurrent norm");
      for (int a = 0; a < 4; a++)
        for (int kind = 0; kind < 2; kind++) {
          Z z = b[i] + (2 * (a >> 1) - 1) * e[kind * 2][i] +
                (2 * (a & 1) - 1) * e[kind * 2 + 1][i];
          test(abs(z) < (Z(7) << W), "affine constant");
          bias[kind][a][i] = z << P;
          if (kind && (a == 1 || a == 2))
            bf[a - 1][i] = down(z);
        }
    }
    for (int j = 0; j < 2; j++) {
      Z sum = 0;
      rf[j] = down(r[j]);
      test(abs(rf[j]) < Q, "readout constant");
      for (int i = 0; i < 32; i++) {
        sum += abs(o[i][j]);
        of[i][j] = down(o[i][j]);
      }
      test(sum < (Z(24) << W), "readout norm");
    }
  }
} net;
using State = array<Z, 32>;
using Small = array<I, 32>;
inline void step(State &s, State &next, int kind, int x) {
  Z v, tmp;
  for (int j = 0; j < 32; j++) {
    v = net.bias[kind][x][j];
    for (int i = 0; i < 32; i++)
      mpz_addmul(v.get_mpz_t(), s[i].get_mpz_t(), net.w[i][j].get_mpz_t());
    mpz_fdiv_q_2exp(v.get_mpz_t(), v.get_mpz_t(), W);
    activation(v, next[j], tmp);
  }
  s.swap(next);
}
