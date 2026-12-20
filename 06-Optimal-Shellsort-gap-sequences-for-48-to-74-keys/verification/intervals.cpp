// Independent replay of the lower streams. Usage: intervals n optimum < n.bin
// Code bit n-1-h selects h. The child intervals run right to left in the
// certificate stream. We check both endpoints of the partition at every node.
// This checker uses rank sets instead of executing the insertion loop.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
using namespace std;

using Mask = __uint128_t;
using Row = array<unsigned char, 74>;
static int n, optimum;
static uint64_t nodes = 0, examples = 0, survivors = 0;
static void check(bool ok) {
  if (!ok) {
    cerr << "invalid stream, costs or partition\n";
    exit(1);
  }
}

static Mask bit(int i) { return Mask(1) << i; }
static int count(Mask m) { return __builtin_popcountll(m) + __builtin_popcountll(m >> 64); }
static int first(Mask m) {
  uint64_t low = uint64_t(m);
  return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(uint64_t(m >> 64));
}

// Take the furthest position of any strictly smaller key.
static int distance(const Row &a) {
  array<int, 74> index;
  Mask seen = 0;
  for (int p = 0; p < n; p++) {
    check(a[p] < n && !(seen & bit(a[p])));
    index[a[p]] = p;
    seen |= bit(a[p]);
  }
  int last = -1, span = 0;
  for (int x = 0; x < n; x++) {
    span = max(span, last - index[x]);
    last = max(last, index[x]);
  }
  return span;
}

// Within each chain, keep the set of previous ranks. A key with j predecessors
// and s smaller predecessors costs j - s + [s > 0]. Output the set in order.
static int price(Row a, Mask code) {
  int result = 0;
  code |= bit(n - 2); // mandatory final gap
  while (code) {
    int h = n - 1 - first(code);
    code &= code - 1;
    for (int r = 0; r < min(h, n - h); r++) {
      Mask prev = 0;
      int j = 0;
      for (int p = r; p < n; p += h) {
        Mask x = bit(a[p]);
        int smaller = count(prev & (x - 1));
        result += j - smaller + (smaller != 0);
        prev |= x;
        ++j;
      }
      if (code)
        for (int p = r; p < n; p += h) {
          a[p] = first(prev);
          prev &= prev - 1;
        }
    }
  }
  return result;
}

// Every input supporting inherited has span at most p. Return the amount
// excluded inside [left,right). Report all tables reaching only the optimum.
static Mask visit(int p, Mask left, Mask right, int inherited) {
  ++nodes;
  check(left + bit(n - 1 - p) == right);
  array<int, 74> scores;
  fill(scores.begin() + p, scores.begin() + n, inherited);
  int k = getchar();
  check(k != EOF);
  examples += k;
  for (int i = 0; i < k; i++) {
    Row a{};
    check(fread(a.data(), 1, n, stdin) == size_t(n));
    int s = max(p, distance(a));
    scores[s] = max(scores[s], price(a, left));
  }
  for (int j = p + 1; j < n; j++)
    scores[j] = max(scores[j], scores[j - 1]);
  check(scores[n - 1] >= optimum);
  uint64_t old = survivors;
  Mask excluded = 0;
  if (scores[n - 1] == optimum) {
    ++survivors;
    cout << optimum;
    for (Mask t = left; t; t &= t - 1)
      cout << ' ' << n - 1 - first(t);
    cout << " 1\n";
  } else {
    ++excluded;
  }

  Mask cursor = right;
  for (int h = p + 1; h < n; h++) {
    Mask cut = left | bit(n - 1 - h);
    check(cut + bit(n - 1 - h) == cursor && left < cut);
    int value = scores[h - 1] + n - h;
    if (value > optimum)
      excluded += cursor - cut;
    else
      excluded += visit(h, cut, cursor, value);
    cursor = cut;
  }
  check(cursor == left + 1 && excluded + (survivors - old) == right - left);
  return excluded;
}

int main(int argc, char **argv) {
  check(argc == 3);
  n = stoi(argv[1]);
  optimum = stoi(argv[2]);
  check(48 <= n && n <= 74 && 0 < optimum && optimum < 10000);
  const int split = n == 48 ? 9 : 10;
  const Mask width = bit(n - 1 - split);
  const int roots = 1 << (split - 1);
  array<bool, 512> visited{};
  Mask excluded = 0;
  for (int i = 0; i < roots; i++) {
    Mask left = 0;
    int base = n - 1;
    for (int k = 0; k < split - 1; k++)
      if ((i >> k) & 1) {
        left |= bit(n - 3 - k);
        base += n - 2 - k;
      }
    int block = int(left / width);
    check(left % width == 0 && block < roots && !visited[block]);
    visited[block] = true;
    excluded += visit(split, left, left + width, base);
  }
  check(getchar() == EOF && !ferror(stdin));
  check(excluded + survivors == bit(n - 2));
  cerr << n << ' ' << nodes << ' ' << examples << ' ' << survivors << '\n';
}
