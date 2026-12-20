// Optional local potentials for the reverse solver. Adjacent here means
// consecutive along r -> (r+g) mod h. All costs in this file are integral.
#pragma once
struct Prices {
  static constexpr int D = 9, K = 11 * D * D * D, inf = 100000000;
  static int index(int r, int k, int a, int b) { return ((r * D + k) * D + a) * D + b; }
  struct Delta {
    int old, key;
  };
  struct Move {
    int r, k, loss;
    vector<Delta> L[D], R[D];
  };
  vector<Move> moves;
  int len[11], par[11], son[11], base[12], sh[11], guard = 0, scale = 1;
  int price[K];
  vector<int> P;
  vector<uint8_t> valid;
  bool active = false;
  int id(int r, int x, int y) const { return base[r] + (x << len[son[r]]) + y; }
  int idL(int r, int u, int x) const { return id(par[r], u, x); }
  void init(int n, int g, int h, int guardGap = 0) {
    check(!active && h > 2 && h <= 11 && (2 * g) % h);
    active = true;
    guard = guardGap;

    if (guard)
      check(guard > g && guard < n && n - guard <= g && (g + guard) % h == 0);
    for (int r = 0; r < h; r++) {
      len[r] = 1 + (n - 1 - r) / h;
      check(len[r] < D);
      son[r] = (r + g) % h;
      par[son[r]] = r;
      sh[r] = (r + g) / h;
    }
    base[0] = 0;
    for (int r = 0; r < h; r++)
      base[r + 1] = base[r] + (1 << (len[r] + len[son[r]]));
    P.resize(base[h]);
    valid.resize(base[h]);
    for (int r = 0; r < h; r++) {
      int s = son[r];
      for (int x = 0; x < 1 << len[r]; x++)
        for (int y = 0; y < 1 << len[s]; y++)
          valid[id(r, x, y)] =
              !((y >> sh[r]) & ~x) && (!guard || !((x >> ((s + guard) / h)) & ~y));
    }
    // All shapes for one residue and its two neighbors. Fix the middle
    // transition first. The sets of left and right choices then separate.
    for (int r = 0; r < h; r++)
      for (int x = 1; x < 1 << len[r]; x++) {
        int k = __builtin_popcount(x);
        for (int z = x; z; z &= z - 1) {
          int bit = z & -z, t = x - bit;
          auto &M = moves.emplace_back();
          M.r = r;
          M.k = k;
          M.loss = max(0, __builtin_popcount(x & (bit - 1)) - 1);
          for (int u = 0; u < 1 << len[par[r]]; u++) {
            int i = idL(r, u, t), j = idL(r, u, x);
            if (valid[i] && valid[j])
              M.L[__builtin_popcount(u)].push_back({i, j});
          }
          for (int y = 0; y < 1 << len[son[r]]; y++) {
            int i = id(r, t, y), j = id(r, x, y);
            if (valid[i] && valid[j])
              M.R[__builtin_popcount(y)].push_back({i, j});
          }
        }
      }
  }
  int delta(const vector<Delta> &args) const {
    int res = inf;
    for (auto x : args)
      res = min(res, P[x.key] - P[x.old]);
    return res;
  }
  // Evaluate the minimum in the pair potential bound, equation (7).
  void setBounds() {
    fill(price, price + K, inf);
    for (auto &m : moves) {
      int l[D], r[D];
      for (int j = 0; j < D; j++) {
        l[j] = delta(m.L[j]);
        r[j] = delta(m.R[j]);
      }
      for (int i = 0; i < D; i++)
        if (l[i] != inf)
          for (int j = 0; j < D; j++)
            if (r[j] != inf) {
              auto &x = price[index(m.r, m.k, i, j)];
              x = min(x, m.loss * scale + l[i] + r[j]);
            }
    }
  }
  void load(const char *path, int n, int g, int h) {
    ifstream f(path);
    int n0, g0, h0, guard0;
    check(bool(f >> n0 >> g0 >> h0 >> guard0 >> scale));
    check(n == n0 && g == g0 && h == h0 && 1 <= scale && scale <= 4096);
    init(n, g, h, guard0);
    for (auto &x : P)
      check(bool(f >> x) && -200000 <= x && x <= 200000);
    f >> ws;
    check(f.eof());
    for (int r = 0; r < h; r++)
      check(!P[base[r]] && !P[base[r + 1] - 1]);
    setBounds();
    vector<Move>().swap(moves);
  }
};
