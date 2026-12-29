// Every real setting of one or two shared hidden coordinates in [-1,1].
// Reuse exact parameter intake and last tanh tables of long_check.cpp.
#include "long_check.cpp"
#include <cstdlib>
using longi = long long;
struct Axis {
  int k;
  I m, r;
};
struct Proof {
  int dir, sg, kind;
  Axis u, v;
  I margin, tag;
};
Small h[2];
Wide start0[2][32], origin[2][32];
Wide allowed;
unsigned banknum, index0, kind, U0;
longi nodes = 0, depthmax = 0, impossible = 0;
int depthlimit = 0;
int orientation = 0;
int goal = 1;
I spacing = 0;
struct Block {
  Wide c[2], tag[2], D, tagD;
  I u[2], v[2];
};
inline Wide mag(Wide a) { return a < 0 ? -a : a; }
inline I wgt(Axis u, int j) { return u.k < 0 ? 0 : net.wf[u.k][j]; }
inline Block eval(Axis u, Axis v, bool full) {
  Block out;
  Wide bound = 0, tagbound = 0;
  for (int s = 0; s < 2; s++) {
    Wide y = Wide(net.rf[0]) * Q, y2 = Wide(net.rf[1]) * Q;
    Wide du = 0, dv = 0;
    for (int j = 0; j < 32; j++) {
      I a = wgt(u, j), b = wgt(v, j);
      Wide t = origin[s][j] + Wide(a) * u.m + Wide(b) * v.m;
      I z = last_tanh(I(t >> F));
      I o = net.of[j][0];
      y += Wide(o) * z;
      y2 += Wide(net.of[j][1]) * z;
      if (full) {
        I dt = Q - I((Wide(z) * z) >> F);
        I alpha = I((Wide(o) * dt) >> F);
        du += Wide(alpha) * a;
        dv += Wide(alpha) * b;
        if (s == 0) {
          // Bound |tanh''| by 1. First upper-round variation
          // in Q units, then its square in Q units.
          I r = I((Wide(abs(a)) * u.r + Wide(abs(b)) * v.r + Q - 1) >> F);
          Wide r2 = (Wide(r) * r + Q - 1) >> F;
          bound += r2 * abs(o);
          tagbound += Wide(r) * abs(net.of[j][1]);
        }
      }
    }
    out.c[s] = y;
    out.tag[s] = index0 < 128 ? -y2 : y2;
    out.u[s] = I(du >> F);
    out.v[s] = I(dv >> F);
  }
  out.D = allowed + ((bound + 1) >> 1);
  out.tagD = allowed + tagbound;
  return out;
}
Proof witness;
inline bool good(const Block &b, Axis u, Axis v) {
  if (goal == 3 && (min(b.tag[0], b.tag[1]) - allowed) * 10 <= q2)
    return false;
  for (int m : {1, -1}) {
    if (goal > 1 && m != orientation)
      continue;
    Wide q = min(m * b.c[1], -m * b.c[0]) - allowed;
    if (10 * q > q2) {
      witness = {orientation,
                 m,
                 m == orientation ? 1 : 0,
                 u,
                 v,
                 I(q >> F),
                 I((min(b.tag[0], b.tag[1]) - allowed) >> F)};
      return true;
    }
  }
  return false;
}
// For any two affine lower-margin constraints f,g, min(f,g) is
// bounded by each convex combination. Maximize the latter exactly
// over the box, using the same curvature allowance for both constraints.
inline bool excluded(const Block &b, int sign, I ru, I rv) {
  if (goal > 1 && sign != orientation)
    return true;
  if (goal == 3 && (min(b.tag[0], b.tag[1]) + b.tagD) * 10 < q2)
    return true;
  constexpr I scale = 1 << 16;
  auto reject = [&](I t) {
    Wide val = (b.D * scale + sign * (t * b.c[1] - (scale - t) * b.c[0])) +
               mag(Wide(t) * b.u[1] - Wide(scale - t) * b.u[0]) * ru +
               mag(Wide(t) * b.v[1] - Wide(scale - t) * b.v[0]) * rv;
    return val * 10 < scale * q2;
  };
  if (reject(0) || reject(scale) || reject(scale / 2))
    return true;
  for (auto a : {b.u, b.v}) {
    if ((a[0] > 0) == (a[1] > 0) && a[0] && a[1]) {
      I p = I(Wide(abs(a[0])) * scale / (abs(a[0]) + abs(a[1])));
      if (reject(p))
        return true;
    }
  }
  return false;
}
bool visit(Axis u, Axis v, int depth) {
  if (spacing)
    test(!(u.m % spacing || v.m % spacing || u.r % spacing || v.r % spacing),
         "spacing alignment");
  ++nodes;
  depthmax = max(depthmax, longi(depth));
  Block b = eval(u, v, true);
  if (good(b, u, v))
    return true;
  if (excluded(b, 1, u.r, v.r) && excluded(b, -1, u.r, v.r))
    return false;
  if (u.r > 0 || v.r > 0) {
    // Only a positive witness is taken from this acceleration.
    // Move a dyadic center near the intersection of the two signed
    // output constraints while keeping the other coordinate fixed.
    for (int k = 0; k < 2; k++) {
      I m = k ? v.m : u.m, r = k ? v.r : u.r;
      if (r == 0)
        continue;
      auto g = k ? b.v : b.u;
      I t = g[1] + g[0];
      if (!t)
        continue;
      Wide q = -(b.c[0] + b.c[1]) / t;
      if (spacing)
        q = (q + (q > 0 ? 1 : -1) * (spacing / 2)) / spacing * spacing;
      if (q == 0 || mag(q) > r)
        continue;
      Axis u0 = u, v0 = v;
      (k ? v0 : u0).m = m + I(q);
      if (good(eval(u0, v0, false), u0, v0))
        return true;
    }
  }
  if (depth >= depthlimit || (u.r <= 1 && v.r <= 1)) {
    ++impossible;
    return false;
  }
  bool first = u.r >= v.r;
  Axis &z = first ? u : v;
  if (spacing && z.r == spacing) {
    z.r = 0;
    I mid = z.m;
    for (I a : {mid - spacing, mid, mid + spacing}) {
      z.m = a;
      if (visit(u, v, depth + 1))
        return true;
    }
    return false;
  }
  z.r /= 2;
  z.m -= z.r;
  if (visit(u, v, depth + 1))
    return true;
  z.m += z.r * 2;
  return visit(u, v, depth + 1);
}
int handle(int only = 0) {
  for (int s = 0; s < 2; s++)
    for (int j = 0; j < 32; j++) {
      Wide b = 0;
      for (int i = 0; i < 32; i++)
        b += Wide(h[s][i]) * net.wf[i][j];
      start0[s][j] = b;
    }
  for (int k = 1; k <= (kind == 2 ? 1 : 2); k++)
    if (!only || k == only)
      for (int i = 0; i < 32; i++)
        for (int l = (k == 1 ? -1 : i + 1); l < (k == 1 ? 0 : 32); l++) {
          for (int s = 0; s < 2; s++)
            for (int j = 0; j < 32; j++) {
              Wide z = start0[s][j] - Wide(h[s][i]) * net.wf[i][j];
              if (l >= 0)
                z -= Wide(h[s][l]) * net.wf[l][j];
              origin[s][j] = z;
            }
          // A mask also gives a bound on the gap, independent of settings
          // and challenge. Drop detrimental signs, allow all other slopes.
          Wide pt = 0, nt = 0;
          for (int j = 0; j < 32; j++) {
            I lgt = I((origin[1][j] - origin[0][j]) >> F);
            Wide z = Wide(lgt) * net.of[j][0];
            if (z > 0)
              pt += z;
            else
              nt -= z;
          }
          if (5 * (max(pt, nt) + 2 * allowed) < q2)
            continue;
          for (int sgn : {-1, 1}) {
            orientation = sgn;
            for (int s = 0; s < 2; s++)
              for (int j = 0; j < 32; j++)
                origin[s][j] += Wide(net.bf[orientation == 1][j]) * Q;
            for (int limit : {5, 10, 20, 32, 48, 60}) {
              depthlimit = limit;
              impossible = 0;
              if (visit({i, 0, Q}, {l, 0, l < 0 ? 0 : Q}, 0))
                return k;
              if (!impossible)
                break;
              if (limit == 60)
                return -1;
            }
            for (int s = 0; s < 2; s++)
              for (int j = 0; j < 32; j++)
                origin[s][j] -= Wide(net.bf[orientation == 1][j]) * Q;
          }
        }
  return 0;
}
