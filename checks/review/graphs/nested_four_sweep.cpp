// Modular search contributed via Michael Jorgensen's Claude Opus review.
// Source recovered from the attached PDF, reformatted with input checks.
// For example, compile with g++ -O3 -march=native -ffast-math -std=c++20
// -pthread nested_four_sweep.cpp -o sweep, then run ./sweep 1299709 518.
//
// For each word subtract the column of each graph's complement. Full recovery
// requires rank 522 in this difference space. A deficit modulo a prime need
// not persist over Q. See docs/CHALLENGES.md for the precise limitation.
//
// Order a candidate quartet by greedily maximizing marginal gains a,b,c,d.
// Enlarging a row span cannot increase a block's marginal gain. The total
// is bounded by 4a, a+3b and a+b+2c. Ties may revisit a quartet.
#include <atomic>
#include <bits/stdc++.h>
#include <thread>
using namespace std;
typedef unsigned u;
static double P;
static long PL;
static const int H = 522;
static int id[7][7];
static vector<u> reps;
static vector<int> cls;
struct Basis {
  int r = 0;
  vector<double> a;
}; // r x 522, row echelon
static inline double md(double x) {
  double r = x - P * floor(x * (1 / P));
  r = r >= P ? r - P : r;
  return r < 0 ? r + P : r;
}
static long inv(long a) {
  long r = 1, e = PL - 2;
  for (; e; e >>= 1, a = a * a % PL)
    if (e & 1)
      r = r * a % PL;
  return r;
}
static int hexv(char c) { return c <= '9' ? c - '0' : c - 'a' + 10; }
// Gaussian elimination. full=true also clears above the pivots. Returns the
// pivot columns.
static vector<int> reduce(vector<double> &M, int R, int C, bool full) {
  vector<int> pv;
  int r = 0;
  for (int c = 0; c < C && r < R; c++) {
    int q = -1;
    for (int i = r; i < R; i++)
      if (M[(size_t)i * C + c] != 0) {
        q = i;
        break;
      }
    if (q < 0)
      continue;
    double *x = &M[(size_t)r * C];
    if (q != r)
      swap_ranges(&M[(size_t)q * C], &M[(size_t)q * C] + C, x);
    double iv = inv((long)x[c]);
    for (int j = c; j < C; j++)
      x[j] = md(x[j] * iv);
    for (int i = full ? 0 : r + 1; i < R; i++)
      if (i != r) {
        double *y = &M[(size_t)i * C], f = y[c];
        if (f != 0) {
          f = P - f;
          for (int j = c; j < C; j++)
            y[j] = md(y[j] + f * x[j]);
        }
      }
    pv.push_back(c);
    r++;
  }
  return pv;
}
static vector<double> kernel(vector<double> M, int R, int &kd) {
  auto pv = reduce(M, R, H, true);
  vector<char> is(H, 0);
  for (int c : pv)
    is[c] = 1;
  vector<int> fr;
  for (int c = 0; c < H; c++)
    if (!is[c])
      fr.push_back(c);
  kd = fr.size();
  vector<double> K((size_t)H * max(kd, 1), 0);
  for (int k = 0; k < kd; k++) {
    K[(size_t)fr[k] * kd + k] = 1;
    for (size_t i = 0; i < pv.size(); i++) {
      double v = M[i * H + fr[k]];
      K[(size_t)pv[i] * kd + k] = v == 0 ? 0 : P - v;
    }
  }
  return K;
}
// Project new block rows onto the kernel of the existing constraints.
// The dimension of their image is exactly the rank gain.
static int gain(const Basis &b, const vector<double> &K, int kd) {
  if (!kd)
    return 0;
  vector<double> T((size_t)b.r * kd, 0);
  for (int i = 0; i < b.r; i++) {
    double *t = &T[(size_t)i * kd];
    for (int c = 0; c < H; c++) {
      double f = b.a[(size_t)i * H + c];
      if (f != 0) {
        const double *k = &K[(size_t)c * kd];
        for (int j = 0; j < kd; j++)
          t[j] += f * k[j];
      }
    } // < 522*p^2 < 2^53
    for (int j = 0; j < kd; j++)
      t[j] = md(t[j]);
  }
  return reduce(T, b.r, kd, false).size();
}
static void graphs() {
  int k = 0;
  for (int j = 0; j < 7; j++)
    for (int i = 0; i < j; i++)
      id[i][j] = id[j][i] = k++;
  cls.assign(1 << 21, -1);
  int c1[7] = {1, 2, 3, 4, 5, 6, 0}, t1[7] = {1, 0, 2, 3, 4, 5, 6};
  vector<array<int, 21>> gen;
  for (int *q : {c1, t1}) {
    array<int, 21> a;
    for (int j = 0; j < 7; j++)
      for (int i = 0; i < j; i++)
        a[id[i][j]] = id[q[i]][q[j]];
    gen.push_back(a);
  }
  for (u m = 0; m < (1u << 21); m++)
    if (cls[m] < 0) {
      int n = reps.size();
      reps.push_back(m);
      vector<u> st{m};
      cls[m] = n;
      while (!st.empty()) {
        u x = st.back();
        st.pop_back();
        for (auto &g : gen) {
          u y = 0;
          for (int b = 0; b < 21; b++)
            if (x >> b & 1)
              y |= 1u << g[b];
          if (cls[y] < 0) {
            cls[y] = n;
            st.push_back(y);
          }
        }
      }
    }
}
static Basis odd(string w, const vector<pair<int, int>> &pr) {
  sort(w.begin(), w.end());
  map<pair<int, int>, int> row;
  vector<vector<int>> M;
  do {
    u a[2] = {0, 0}, b[2] = {0, 0};
    int s[7];
    for (int i = 0; i < 7; i++)
      s[i] = hexv(w[i]);
    for (int j = 0; j < 7; j++)
      for (int i = 0; i < j; i++)
        for (int q = 0; q < 2; q++) {
          int x = ((s[i] >> (2 * q)) & 1) * ((s[j] >> (2 * q + 1)) & 1) +
                  ((s[j] >> (2 * q)) & 1) * ((s[i] >> (2 * q + 1)) & 1);
          if (x >= 1)
            a[q] |= 1u << id[i][j];
          if (x == 2)
            b[q] |= 1u << id[i][j];
        }
    for (size_t g = 0; g < reps.size(); g++) {
      int x = __builtin_popcount(reps[g] & a[0]) +
              __builtin_popcount(reps[g] & b[0]),
          y = __builtin_popcount(reps[g] & a[1]) +
              __builtin_popcount(reps[g] & b[1]);

      auto it = row.find({x, y});
      int r;
      if (it == row.end()) {
        r = M.size();
        row[{x, y}] = r;
        M.emplace_back(reps.size(), 0);
      } else
        r = it->second;
      M[r][g]++;
    }
  } while (next_permutation(w.begin(), w.end()));
  vector<double> X(M.size() * H);
  for (size_t i = 0; i < M.size(); i++)
    for (int j = 0; j < H; j++)
      X[i * H + j] = md((double)M[i][pr[j].first] - M[i][pr[j].second] + P);
  Basis e;
  e.r = reduce(X, M.size(), H, false).size();
  X.resize((size_t)e.r * H);
  e.a = X;
  return e;
}
int main(int c, char **v) {
  if (c < 3) {
    cerr << "usage: sweep PRIME TARGET [control words...]\n";
    return 2;
  }
  auto number = [](string_view v) {
    int n = 0;
    auto [ptr, err] = from_chars(v.data(), v.data() + v.size(), n);
    return err == errc{} && ptr == v.data() + v.size() ? n : -1;
  };
  PL = number(v[1]);
  P = PL;
  int T = number(v[2]);
  if (PL <= 5040 || PL >= 3000000 || T <= 0 || T > H) {
    cerr << "Expected prime in (5040,3000000), target in [1,522]\n";
    return 2;
  }
  for (long k = 2; k * k <= PL; k++)
    if (PL % k == 0) {
      cerr << "Expected a prime\n";
      return 2;
    }
  for (int i = 3; i < c; i++)
    if (string(v[i]).size() != 7 ||
        string(v[i]).find_first_not_of("0123456789abcdef") != string::npos) {
      cerr << "Expected seven lowercase hexadecimal digits per control word\n";
      return 2;
    }
  static_assert(sizeof(long) >= 8 && numeric_limits<double>::digits >= 53);
  auto t0 = chrono::steady_clock::now();
  auto el = [&] {
    return chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  };
  assert(PL > 5040 && PL < 3000000);
  graphs();
  assert(reps.size() == 1044);
  vector<pair<int, int>> pr;
  for (int g = 0; g < 1044; g++) {
    int h = cls[(1u << 21) - 1 - reps[g]];
    assert(g != h);
    if (g < h)
      pr.push_back({g, h});
  }
  assert((int)pr.size() == H);
  // nested words: each vertex is outside, in the larger set only, or in both,
  // for each question. Swapping the two questions changes nothing.
  string D = "013457cdf";
  vector<string> W;
  long all = 0;
  function<void(int, string)> rec = [&](int s, string w) {
    if (w.size() == 7) {
      all++;
      string z = w;
      for (char &x : z) {
        int h = hexv(x);
        x = "0123456789abcdef"[(h >> 2) | ((h & 3) << 2)];
      }
      sort(z.begin(), z.end());
      if (w <= z)
        W.push_back(w);
      return;
    }
    for (int i = s; i < 9; i++)
      rec(i, w + D[i]);
  };
  rec(0, "");
  assert(all == 6435 && W.size() == 3312);
  for (int i = 3; i < c; i++)
    W.push_back(v[i]);
  int n = W.size();
  vector<Basis> A(n);
  {
    atomic<int> nx{0};
    auto f = [&] {
      for (int i; (i = nx++) < n;)
        A[i] = odd(W[i], pr);
    };
    thread a(f), b(f);
    a.join();
    b.join();
  }
  vector<int> I;
  for (int i = 0; i < n; i++)
    if (4 * A[i].r >= T)
      I.push_back(i);
  sort(I.begin(), I.end(), [&](int x, int y) { return A[x].r > A[y].r; });
  printf("prime %ld     target %d/522   nested words %ld, %d after symmetry "
         "(+%d control)     first-word candidates %zu\n",
         PL, T, all, n - max(0, c - 3), max(0, c - 3), I.size());
  fflush(stdout);

  atomic<int> nx{0}, mx{0};
  atomic<long> np{0}, nt{0}, nq{0};
  mutex mu;
  vector<string> hits;
  auto work = [&] {
    for (int z; (z = nx++) < (int)I.size();) {
      int i = I[z], k1, ai = A[i].r;
      auto K1 = kernel(A[i].a, ai, k1);
      vector<int> g1(n, 0);
      for (int j = 0; j < n; j++)
        if (A[j].r <= ai)
          g1[j] = gain(A[j], K1, k1);
      for (int j = 0; j < n; j++)
        if (A[j].r <= ai && ai + 3 * g1[j] >= T) {
          np++;
          int p = ai + g1[j], k2;
          vector<double> M = A[i].a;
          M.insert(M.end(), A[j].a.begin(), A[j].a.end());
          auto K2 = kernel(M, ai + A[j].r, k2);
          assert(k2 == H - p);
          vector<int> g2(n, -1), C;
          int need = (T - p + 1) / 2, best = 0;
          auto ok = [&](int k) { return A[k].r <= ai && g1[k] <= g1[j]; };
          for (int k = 0; k < n; k++)
            if (ok(k) && g1[k] >= need) {
              g2[k] = gain(A[k], K2, k2);
              best = max(best, g2[k]);
              if (g2[k] >= need)
                C.push_back(k);
            }
          if (C.empty())
            continue;
          for (int k = 0; k < n; k++)
            if (ok(k) && g2[k] < 0 && g1[k] >= T - p - best)
              g2[k] = gain(A[k], K2, k2);
          for (int k : C) {
            int t = p + g2[k];
            vector<int> L;
            for (int l = 0; l < n; l++)
              if (g2[l] >= 0 && g2[l] <= g2[k] && g2[l] >= T - t)
                L.push_back(l);
            if (L.empty())
              continue;
            nt++;
            vector<double> N = M;
            N.insert(N.end(), A[k].a.begin(), A[k].a.end());
            int k3;
            auto K3 = kernel(N, ai + A[j].r + A[k].r, k3);
            assert(k3 == H - t);
            for (int l : L) {
              nq++;
              int f = t + gain(A[l], K3, k3), m = mx;
              while (f > m && !mx.compare_exchange_weak(m, f))
                ;
              if (f >= T) {
                array<string, 4> s = {W[i], W[j], W[k], W[l]};
                sort(s.begin(), s.end());
                lock_guard<mutex> q(mu);
                hits.push_back(s[0] + " " + s[1] + " " + s[2] + " " + s[3] +
                               "         odd rank " + to_string(f));
              }
            }
          }
        }
    }
  };

  thread a(work), b(work);
  a.join();
  b.join();
  sort(hits.begin(), hits.end());
  hits.erase(unique(hits.begin(), hits.end()), hits.end());
  printf("COMPLETE     pairs %ld   triples %ld     quadruples evaluated %ld   "
         "best odd rank met %d     designs reaching target %zu      (%.0fs)\n",
         (long)np, (long)nt, (long)nq, (int)mx, hits.size(), el());
  for (auto &h : hits)
    puts(h.c_str());
}
