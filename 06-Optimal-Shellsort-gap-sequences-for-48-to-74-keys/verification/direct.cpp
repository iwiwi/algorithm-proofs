// Independent forward check of the four published tables with gap 26.
// No bounds, fitted potentials, layer hash tables or GPU code.
// At a group of k chains the x smallest starts and y smallest targets
// occupy the rightmost x and y chains, respectively (exchange lemma).
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <string>
#include <vector>
using namespace std;
using Mask = uint64_t;

static void require(bool ok) { if (!ok) abort(); }
static Mask bit(int i) { return Mask(1) << i; }
static int countOf(Mask x) { return __builtin_popcountll(x); }

struct Tips {
  // Full charges at gaps 7, 4, 1. The marked rank begins at the last
  // occupied position of each nonempty gap-9 residue, in turn.
  int unit[9], width[9];
  vector<array<unsigned char, 9>> charge;
  explicit Tips(int n) {
    int size = 1;
    for (int r = 0; r < 9; ++r) {
      unit[r] = size;
      width[r] = 2 + (n - 1 - r) / 9;
      size *= width[r];
    }
    charge.resize(size);
    Mask columns[8][7] = {}, initial[8][7][51] = {};
    for (int d : {7, 4, 1})
      for (int p = 0; p < n; ++p) {
        columns[d][p % d] |= bit(p);
        initial[d][p % d][p / d + 1] = columns[d][p % d];
      }
#pragma omp parallel for schedule(static)
    for (int i = 0; i < size; ++i) {
      int z = i, tip[9];
      Mask mask = 0;
      for (int r = 0; r < 9; ++r) {
        int v = z % width[r];
        z /= width[r];
        tip[r] = r + 9 * (v - 1);
        for (int j = 0; j < v; ++j) mask |= bit(r + 9 * j);
      }
      for (int d : {7, 4, 1}) {
        Mask packed = 0;
        int length[7];
        for (int r = 0; r < d; ++r) {
          length[r] = countOf(mask & columns[d][r]);
          packed |= initial[d][r][length[r]];
        }
        for (int r = 0; r < 9; ++r) {
          int p = tip[r];
          if (p < 0) continue;
          int a = countOf((bit(p) - 1) & mask & columns[d][p % d]);
          charge[i][r] += p / d - a + (a != 0);
          tip[r] = p % d + d * (length[p % d] - 1);
        }
        mask = packed;
      }
    }
  }
};

struct Part {
  Mask set = 0, removable = 0;
  int index = 0;
};

static int forward(int n, bool extra, const Tips &tips) {
  int end = n - 1;
  vector<vector<int>> groups;
  for (int len : {1, 2})
    for (int r = 0; r < 9; ++r) {
      vector<int> starts;
      for (int p = r; p < 26; p += 9)
        if (len == 1 + (p + 26 < n) && !(extra && (p == 0 || p + 26 == end)))
          starts.push_back(p);
      if (!starts.empty()) groups.push_back(starts);
    }
  if (extra) {
    groups.push_back({0});
    groups.push_back({end - 26});
  }

  // Encode a group of two-element chains by x*(x+1)/2 + y.
  // Removing the leftmost included start lowers the digit by x.
  // Removing the leftmost included target lowers it by 1.
  size_t offset[50] = {}, stride = 1;
  vector<Part> low(1), high(1);
  for (const auto &group : groups) {
    vector<Part> &part = low.size() < 18000 ? low : high;
    vector<Part> next;
    int k = int(group.size());
    bool pair = group[0] + 26 < n;
    for (int x = 0; x <= k; ++x)
      for (int y = 0; y <= (pair ? x : 0); ++y) {
        Part added;
        for (int j = 1; j <= x; ++j) added.set |= bit(group[k - j]);
        for (int j = 1; j <= y; ++j) added.set |= bit(group[k - j] + 26);
        if (x > y) {
          int p = group[k - x];
          added.removable |= bit(p);
          offset[p] = (pair ? x : 1) * stride;
        }
        if (y) {
          int p = group[k - y] + 26;
          added.removable |= bit(p);
          offset[p] = stride;
        }
        for (int p = 0; p < n; ++p)
          if (added.set & bit(p)) added.index += tips.unit[p % 9];
        for (Part old : part)
          next.push_back({old.set | added.set, old.removable | added.removable,
                          old.index + added.index});
      }
    part.swap(next);
    stride = low.size() * high.size();
  }
  require((low.back().set | high.back().set) == bit(n) - 1);
  require(!extra || (high.back().set & (1 | bit(end))) == (1 | bit(end)));
  Mask before[50] = {};
  for (int i = 0; i < n; ++i) {
    require(offset[i] > 0);
    for (int j = i - 9; j >= 0; j -= 9) before[i] |= bit(j);
  }
  vector<size_t> rows[51];
  size_t valid = 0;
  for (size_t i = 0; i < high.size(); ++i) {
    auto &p = high[i];
    if (extra && (p.set & bit(end))) {
      if (!(p.set & 1)) continue;
      p.removable &= ~Mask(1);
    }
    rows[countOf(p.set)].push_back(i);
    valid += low.size();
  }
  require(valid == (extra ? stride / 9 * 8 : stride));
  // A high-digit predecessor is in an earlier rank. A low-digit
  // predecessor is to the left in this row. No row needs a peer.
  unique_ptr<uint16_t[]> dp(new uint16_t[stride]);
  uint64_t edges = 0;
  for (const auto &level : rows) {
    if (level.empty()) continue;
#pragma omp parallel for schedule(dynamic) reduction(+ : edges)
    for (size_t k = 0; k < level.size(); ++k) {
      size_t i = level[k], id = i * low.size();
      auto row = high[i];
      for (const auto &col : low) {
        Mask m = row.set | col.set, moves = row.removable | col.removable;
        const auto &later = tips.charge[row.index + col.index];
        require(!m || moves);
        int best = 0;
        edges += countOf(moves);
        for (Mask u = moves; u; u &= u - 1) {
          int p = __builtin_ctzll(u);
          int a = countOf(before[p] & m);
          int score = dp[id - offset[p]] + p / 9 - a + (a != 0) + later[p % 9];
          best = max(best, score);
        }
        dp[id++] = uint16_t(best);
      }
    }
  }
  int result = n - 26 + extra + dp[stride - 1];
  cout << n << (extra ? " with extra gap " + to_string(end) : " alone")
       << "  states " << valid << "  transitions " << edges << "  maximum " << result << endl;
  return result;
}

int main() {
  for (int n : {48, 49, 50}) {
    Tips t(n);
    if (n == 48) {
      require(forward(n, false, t) == 418);
      require(forward(n, true, t) == 418);
    }
    if (n == 49) require(forward(n, true, t) == 432);
    if (n == 50) require(forward(n, false, t) == 445);
  }
}
