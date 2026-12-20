// Standalone certificate checker: C++17, standard library only. Usage:
// check n threshold split < proof.bin
// Prints *all* single tables whose threshold was not certified, in execution order.
#include <iostream>
#include <vector>
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <string>
using namespace std;
using Count = uint64_t;
int n, threshold, split;
Count tables = 0, nodes = 0, witnesses = 0, exceptions = 0;
// Count up to 2^78 tables, using a carry beyond a 64-bit word.
unsigned carry = 0;
void cover(Count a) {
  tables += a;
  carry += tables < a;
}
vector<int> gaps;
void require(bool ok) {
  if (!ok) {
    cerr << "invalid certificate or parameters\n";
    exit(1);
  }
}
int readByte() {
  int x = cin.get();
  require(x >= 0);
  return x;
}
int countComparisons(unsigned char *a) {
  int result = 0;
  for (auto it = gaps.rbegin(); it != gaps.rend(); ++it) {
    int d = *it;
    for (int i = d; i < n; i++) {
      int j = i;
      unsigned char key = a[i];
      while (j >= d) {
        result++;
        if (a[j - d] < key)
          break;
        a[j] = a[j - d];
        j -= d;
      }
      a[j] = key;
    }
  }
  return result;
}
void visit(int p, int inherited) {
  nodes++;
  vector<int> best(n, inherited);
  int k = readByte();
  witnesses += k;
  for (int i = 0; i < k; i++) {
    unsigned char a[80];
    bool seen[80] = {};
    require(bool(cin.read(reinterpret_cast<char *>(a), n)));
    for (int j = 0; j < n; j++) {
      require(a[j] < n && !seen[a[j]]);
      seen[a[j]] = true;
    }
    // Only longer inversions than the greatest found can change the span.
    int span = 0;
    for (int j = 0; j + span + 1 < n; j++)
      for (int t = n - 1; t > j + span; t--)
        if (a[j] > a[t]) {
          span = t - j;
          break;
        }
    int c = countComparisons(a);
    best[span] = max(best[span], c);
  }
  for (int s = 1; s < n; s++)
    best[s] = max(best[s], best[s - 1]);
  cover(1);
  if (best[n - 1] < threshold) {
    exceptions++;
    cout << best[n - 1];
    for (auto it = gaps.rbegin(); it != gaps.rend(); it++)
      cout << " " << *it;
    cout << "\n";
  }
  for (int q = p + 1; q < n; q++) {
    int b = best[q - 1] + n - q;
    if (b >= threshold)
      cover(Count(1) << (n - 1 - q));
    else {
      gaps.push_back(q);
      visit(q, b);
      gaps.pop_back();
    }
  }
}
int main(int argc, char **argv) {
  require(argc == 4);
  n = atoi(argv[1]);
  threshold = atoi(argv[2]);
  split = atoi(argv[3]);
  require(n >= 2 && n <= 80 && split >= max(1, n - 64) && split < n && split <= 64 &&
          threshold > 0);
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  for (Count i = 0; i < (Count(1) << (split - 1)); i++) {
    gaps = {1};
    int base = n - 1;
    for (int j = 2; j <= split; j++)
      if (i & (Count(1) << (j - 2))) {
        gaps.push_back(j);
        base += n - j;
      }
    visit(split, base);
  }
  require(cin.peek() == EOF && !cin.bad());
  require(carry == (n >= 66 ? 1u << (n - 66) : 0u) &&
          tables == (n >= 66 ? Count(0) : Count(1) << (n - 2)));
  cerr << "n " << n << " threshold " << threshold << " tables ";
  string count = "1";
  for (int k = 2; k < n; k++) {
    int c = 0;
    for (auto j = count.rbegin(); j != count.rend(); j++) {
      int v = (*j - '0') * 2 + c;
      *j = '0' + v % 10;
      c = v / 10;
    }
    if (c)
      count.insert(count.begin(), '1');
  }
  cerr << count;
  cerr << " nodes " << nodes << " witnesses " << witnesses << " exceptions " << exceptions
       << endl;
}
