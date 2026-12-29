// Evaluate a sorted menu at a specified edit cost. Rational settings
// are floored on the Q grid. The final error allowance covers the two
// extra setting floors (at most 96 units).
#include "boxes.cpp"
#include <string>
#include <vector>
template <class Fnc> void enumerate(int count, Fnc f) {
  for (int s = 0; s < 2; s++)
    for (int j = 0; j < 32; j++) {
      Wide a = 0;
      for (int i = 0; i < 32; i++)
        a += Wide(h[s][i]) * net.wf[i][j];
      start0[s][j] = a;
    }
  for (int i = 0; i < 32; i++)
    for (int l = (count == 1 ? -1 : i + 1); l < (count == 1 ? 0 : 32); l++) {
      for (int s = 0; s < 2; s++)
        for (int j = 0; j < 32; j++) {
          Wide z = start0[s][j] - Wide(h[s][i]) * net.wf[i][j];
          if (l >= 0)
            z -= Wide(h[s][l]) * net.wf[l][j];
          origin[s][j] = z;
        }
      for (int sgn : {-1, 1}) {
        orientation = sgn;
        for (int s = 0; s < 2; s++)
          for (int j = 0; j < 32; j++)
            origin[s][j] += Wide(net.bf[orientation == 1][j]) * Q;
        if (f(i, l))
          return;
        for (int s = 0; s < 2; s++)
          for (int j = 0; j < 32; j++)
            origin[s][j] -= Wide(net.bf[orientation == 1][j]) * Q;
      }
    }
}
int bad;
vector<I> uvals;
struct RR {
  int a, b;
};
Axis enclosure(int k, RR range) {
  if (k < 0)
    return {k, 0, 0};
  I v = uvals[range.a], w = uvals[range.b], m = (v + w) / 2;
  return {k, m, max(m - v, w - m)};
}
bool exists(int i, int j, RR a, RR b) {
  Axis u = enclosure(i, a), v = enclosure(j, b);
  Block box = eval(u, v, true);
  if (excluded(box, 1, u.r, v.r) && excluded(box, -1, u.r, v.r))
    return false;
  if (a.a == a.b && b.a == b.b) {
    if (good(box, u, v))
      return true;
    ++bad;
    return false;
  }
  if (a.b - a.a >= b.b - b.a) {
    int m = (a.b + a.a) / 2;
    return exists(i, j, {a.a, m}, b) || exists(i, j, {m + 1, a.b}, b);
  } else {
    int m = (b.b + b.a) / 2;
    return exists(i, j, a, {b.a, m}) || exists(i, j, a, {m + 1, b.b});
  }
}
bool fixedAlphabet(unsigned n) {
  bool ans = false;
  bad = 0;
  enumerate(n, [&](int i, int j) {
    int m = int(uvals.size() - 1);
    ans = exists(i, j, {0, m}, {0, j < 0 ? 0 : m});
    return ans;
  });
  test(ans || !bad, "ambiguous setting");
  return ans;
}
void filluniform(int n) {
  uvals.clear();
  for (int j = 0; j <= n; j++)
    uvals.push_back(-Q + 2 * Q * j / n);
}
