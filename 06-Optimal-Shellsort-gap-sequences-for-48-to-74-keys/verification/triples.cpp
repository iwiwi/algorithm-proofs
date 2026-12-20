// Cross-check the shared local price calculation of the CPU and GPU runs.
// Enumerate all compatible triples of physical residue shapes directly.
#include "core.h"
static void check(bool ok) {
  if (!ok) {
    cerr << "potential comparison failed\n";
    exit(1);
  }
}
#include "prices.hpp"

struct Pair {
  int weight;
  bool valid;
};

static void verify(const char *name) {
  ifstream f(name);
  int n, g, h, guard, scale;
  check(bool(f >> n >> g >> h >> guard >> scale));
  check(48 <= n && n <= 74 && h == 11 && (g == 21 || g == 30 || g == 32));
  check(guard == (n == 69 && g == 21 ? 56 : 0));
  Prices optimized;
  optimized.load(name, n, g, h);

  // Derive membership implications by enumerating array positions.
  // A shape is indexed by its ordinary binary mask within one residue.
  int size[11] = {}, cardinality[128] = {};
  for (int i = 0; i < n; ++i)
    ++size[i % h];
  for (int x = 1; x < 128; ++x)
    cardinality[x] = 1 + cardinality[x & (x - 1)];
  static Pair pairData[11][128][128];
  for (int a = 0; a < h; ++a) {
    int b = (a + g) % h;
    for (int x = 0; x < (1 << size[a]); ++x)
      for (int y = 0; y < (1 << size[b]); ++y) {
        auto &d = pairData[a][x][y];
        check(bool(f >> d.weight));
        d.valid = true;
        for (int j = b; j < n; j += h)
          if (j >= g && (y >> (j / h) & 1) && !(x >> ((j - g) / h) & 1))
            d.valid = false;
        for (int j = a; guard && j < n; j += h)
          if (j >= guard && (x >> (j / h) & 1) && !(y >> ((j - guard) / h) & 1))
            d.valid = false;
      }
  }
  f >> ws;
  check(f.eof());
  uint64_t trials = 0;
  int cells = 0;
  for (int r = 0; r < h; ++r) {
    int a = (r + h * n - g) % h, b = (r + g) % h;
    int result[9][9][9];
    for (auto &plane : result)
      for (auto &row : plane)
        fill(row, row + 9, Prices::inf);
    for (int x = 1; x < (1 << size[r]); ++x)
      for (int j = 0; j < size[r]; ++j) {
        if (!(x >> j & 1))
          continue;
        int prev = x ^ (1 << j);
        int loss = max(0, cardinality[x % (1 << j)] - 1);
        for (int u = 0; u < (1 << size[a]); ++u) {
          auto &left = pairData[a][u][x];
          auto &oldLeft = pairData[a][u][prev];
          if (!left.valid || !oldLeft.valid)
            continue;
          for (int v = 0; v < (1 << size[b]); ++v) {
            auto &right = pairData[r][x][v];
            auto &oldRight = pairData[r][prev][v];
            if (!right.valid || !oldRight.valid)
              continue;
            ++trials;
            int price = scale * loss + left.weight + right.weight - oldLeft.weight -
                        oldRight.weight;
            auto &best = result[cardinality[x]][cardinality[u]][cardinality[v]];
            best = min(best, price);
          }
        }
      }
    for (int x = 0; x < 9; ++x)
      for (int u = 0; u < 9; ++u)
        for (int v = 0; v < 9; ++v) {
          int t = result[x][u][v];
          check(t == optimized.price[Prices::index(r, x, u, v)]);
          cells += t != Prices::inf;
        }
  }
  cout << n << ' ' << g << "  " << trials << " triples, " << cells << " finite minima\n";
}

int main(int argc, char **argv) {
  check(argc >= 2);
  for (int i = 1; i < argc; ++i)
    verify(argv[i]);
}
