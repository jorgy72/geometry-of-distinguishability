// Project-specific manifest is in cases.py. Fast discovery uses binary64
// initial states. Check selected gains independently with 448-bit state
// recurrence and the frozen binary64 weights.
#include "alphabet.cpp"
bool impossible_gap() {
  Wide total = 0;
  for (int j = 0; j < 32; j++) {
    Wide up = 0, down = 0;
    for (int i = 0; i < 32; i++) {
      Wide c = Wide(h[1][i] - h[0][i]) * net.wf[i][j];
      if (c > 0)
        up += c;
      else
        down -= c;
    }
    I cap = I(min(Wide(2 * Q), (max(up, down) + Q - 1) >> F));
    total += Wide(cap) * abs(net.of[j][0]);
  }
  return (total + 2 * allowed) * 5 < q2;
}

#include <string>
static vector<vector<I>> menus;
static void make_menus() {
  menus = {{-Q, Q}};
  vector<I> nine;
  for (int a : {-512, -496, -442, -353, -39, 398, 421, 470, 512})
    nine.push_back(I(a) * (Q >> 9));
  menus.push_back(nine);
  filluniform(8);
  menus.push_back(uvals);
  vector<I> u;
  for (int a : {-4096, -3992, -3967, -3866, -3528, -3295, -2825, -307, 3196,
                3366, 3679, 4096})
    u.push_back(I(a) * (Q >> 12));
  menus.push_back(u);
  u.clear();
  for (int a : {-8388608, -8290745, -8170497, -8036587, -7649565, -6455561,
                -6174721, -5778704, -5224449, -622080, 6177050, 7396066,
                7828478, 8208896, 8388608})
    u.push_back(I(a) * (Q >> 23));
  menus.push_back(u);
  filluniform(14);
  menus.push_back(uvals);
  filluniform(173);
  menus.push_back(uvals);
}
static bool zero_cost() {
  for (int y = 0; y < 2; y++) {
    Wide yes = q2 * 64, rev = q2 * 64;
    for (int c = 0; c < 2; c++) {
      Wide a = Wide(net.rf[0]) * Q;
      for (int j = 0; j < 32; j++) {
        Wide v = 0;
        for (int i = 0; i < 32; i++)
          v += Wide(h[c][i]) * net.wf[i][j];
        I s = last_tanh(I(v >> F) + net.bf[y][j]);
        a += Wide(s) * net.of[j][0];
      }
      if (c == 0)
        a = -a;
      yes = min(yes, a);
      rev = min(rev, -a);
    }
    test(mag(10 * max(yes, rev) - q2) > 10 * allowed, "zero undecided");
    if (10 * max(yes, rev) > q2)
      return true;
  }
  return false;
}
int main(int argc, char **argv) {
  bool exact_mode = argc == 2 && string(argv[1]) == "verify";
  if (argc > 2 || (argc == 2 && !exact_mode))
    return 2;
  setup();
  check_saturation();
  make_menus();
  // Error budget in Q units. Two grid units for the verified state.
  // Stage one uses an approximate input state only to identify candidates.
  // Pre-activation floors, table, readout and two first derivatives:
  // 24*(34+23)+33+2*(47*24*2+13)<8192 before incoming state error.
  U0 = exact_mode ? 2 : 64;
  allowed = Wide(Q) * (8192 + 288LL * U0);
  puts("seed,bank,index,cost,y,s,i,vi,j,vj,lower,miss2,miss9,miss9even,miss12,"
       "miss15,miss15even,miss174");
  while (fread(&seed, 4, 1, stdin) == 1) {
    net.load();
    unsigned size;
    readin(size);
    for (unsigned k = 0; k < size; k++) {
      readin(banknum);
      readin(index0);
      cas = index0;
      blk = banknum;
      if (!exact_mode) {
        readin(h);
      } else {
        int8_t stream[96][2];
        readin(stream);
        State a[2], next;
        for (int c = 0; c < 2; c++) {
          for (auto &x : a[c])
            x = 0;
          step(a[c], next, 0, 2 * c + (index0 >= 128));
        }
        for (int t = 0; t < 96; t++) {
          test(abs(stream[t][0]) == 1 && abs(stream[t][1]) == 1, "bad stream");
          for (int c = 0; c < 2; c++)
            step(a[c], next, 1, 2 * (stream[t][0] == 1) + (stream[t][1] == 1));
        }
        for (int c = 0; c < 2; c++)
          for (int j = 0; j < 32; j++) {
            Z x = a[c][j] >> (P - F);
            h[c][j] = x.get_si();
          }
      }
      if (zero_cost() || impossible_gap()) {
        test(!exact_mode, "excluded case");
        continue;
      }
      goal = 1;
      kind = 1;
      spacing = 0;
      witness = {};
      int ret = handle(0);
      test(ret >= 0, "continuous undecided");
      if (!ret) {
        test(!exact_mode, "continuous loss");
        continue;
      }
      auto w = witness;
      uvals = menus[0];
      if (fixedAlphabet(ret)) {
        test(!exact_mode, "endpoint feasible");
        continue;
      }
      printf("%u,%u,%u,%d,%d,%d,%d,%ld,%d,%ld,%ld,1", seed, banknum, index0,
             ret, w.dir, w.sg, w.u.k, (long)w.u.m, w.v.k, (long)w.v.m,
             (long)w.margin);
      for (int z = 1; z < 7; z++) {
        uvals = menus[z];
        printf(",%d", int(!fixedAlphabet(ret)));
      }
      puts("");
      fflush(stdout);
    }
    fprintf(stderr, "done %u, %u cases, cpu %.2fs\n", seed, size,
            double(clock()) / CLOCKS_PER_SEC);
  }
  test(feof(stdin), "stream");
}
