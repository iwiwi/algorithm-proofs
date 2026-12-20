// Convert the detached n=48 example tree into consecutive intervals.
// Each emitted row is just its smallest table code and one example.
// Neither this program nor its input needs to be trusted by the Lean checker.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
using namespace std;
static void require(bool ok) {
  if (!ok) {
    cerr << "invalid interval input or output" << endl;
    exit(1);
  }
}
using Code = uint64_t;
using Array = array<unsigned char, 48>;
const Code endCode = Code(1) << 46;
struct Entry {
  Array a;
  int b;
};
struct Row {
  Code start, stop;
  Array a;
};
vector<Row> out;
int score(Array a, Code p) {
  int b = 0;
  for (int h = 47; h > 0; --h)
    if (h == 1 || (p >> (47 - h) & 1)) {
      for (int i = h; i < 48; i++) {
        for (int j = i; j >= h; j -= h) {
          b++;
          if (a[j - h] < a[j])
            break;
          swap(a[j - h], a[j]);
        }
      }
    }
  return b;
}
void visit(int p, Code t, Entry inherited) {
  Entry b[48];
  for (auto &e : b)
    e = inherited;
  int k = getchar();
  require(k >= 0);
  for (int i = 0; i < k; i++) {
    Array a;
    require(fread(a.data(), 48, 1, stdin) == 1);
    int s = p;
    for (int x = 0; x + s + 1 < 48; x++)
      for (int y = 47; y > x + s; y--)
        if (a[x] > a[y]) {
          s = y - x;
          break;
        }
    int c = score(a, t);
    if (c > b[s].b)
      b[s] = {a, c};
  }
  for (int q = p + 1; q < 48; q++)
    if (b[q - 1].b > b[q].b)
      b[q] = b[q - 1];
  int q = 47;
  while (q > p && b[q - 1].b >= 419)
    q--;
  require(b[q].b >= 418);
  out.push_back({t, t + (Code(1) << (47 - q)), b[q].a});
  while (q > p) {
    int need = 419 - (48 - q);
    if (b[q - 1].b < need) {
      q--;
      continue;
    }
    int r = q - 1;
    while (r > p && b[r - 1].b >= need)
      r--;
    out.push_back({t + (Code(1) << (47 - q)), t + (Code(1) << (47 - r)), b[r].a});
    q = r;
  }
  for (int j = p + 1; j < 48; j++) {
    Entry c = b[j - 1];
    c.b += 48 - j;
    if (c.b < 419)
      visit(j, t + (Code(1) << (47 - j)), c);
  }
}
int main() {
  for (int i = 0; i < 256; i++) {
    Code v = 0;
    Entry e;
    for (int j = 0; j < 48; j++)
      e.a[j] = j;
    for (int h = 2; h <= 9; h++)
      if (i >> (h - 2) & 1)
        v |= Code(1) << (47 - h);
    e.b = score(e.a, v);
    visit(9, v, e);
  }
  require(getchar() == EOF && !ferror(stdin));
  sort(out.begin(), out.end(), [](auto &a, auto &b) { return a.start < b.start; });
  Code cur = 0;
  int exceptions = 0;
  for (Row &row : out) {
    require(cur == row.start);
    if (score(row.a, row.start) < 419) {
      require(row.stop == row.start + 1);
      exceptions++;
    }
    cur = row.stop;
    for (int i = 0; i < 6; i++)
      putchar(row.start >> (8 * i) & 255);
    require(fwrite(row.a.data(), 48, 1, stdout) == 1);
  }
  require(cur == endCode && exceptions == 2);
  cerr << "rows " << out.size() << " exceptions " << exceptions << '\n';
}
