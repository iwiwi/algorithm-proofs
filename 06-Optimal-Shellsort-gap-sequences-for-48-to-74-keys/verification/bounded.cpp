// Exact comparison maximization by a relaxed height-vector DP and a
// sparse reverse search on the actual threshold sets. See the main paper.
// replay.py supplies a target and leading gaps for each table on stdin.
// If a supplied floor is above the true maximum this reports a strict bound.
// A resource error aborts the process and never reports such a bound.
#include "core.h"
using Q = uint64_t;
using Count = uint32_t;
static void verify(bool b, int line) {
  if (!b) {
    cerr << "bounded check at line " << line << " failed" << endl;
    abort();
  }
}
#define check(x) verify((x), __LINE__)
#include "prices.hpp"
#ifdef PRICEGPU
#include "pricegpu.h"
#endif
static Prices model;
static U bit(int p) { return U(1) << p; }
static int pc(U x) { return popbits(x); }
static int fst(U x) { return firstbit(x); }
static int n, g, h, constant, boundShift;
static U full, lead, before[MAX_N], need[MAX_N], nonhead[MAX_N], headsTo[MAX_N], last;
static vector<int> steps;
static Q weights[16];
static constexpr Q rowmask = (Q(1) << 35) - 1;

static double t0;
static U shapeMask[11];
static int nlo[11];

// Evaluate the two terms of the potential that can change with a key.
struct Shapes {
  int m[11], q[11], sum = 0;
  void extract(U x) {
    for (int i = 0; i < h; i++) {
#ifdef __BMI2__
      m[i] = _pext_u64(Q(x), Q(shapeMask[i])) |
             (_pext_u64(Q(x >> 64), Q(shapeMask[i] >> 64)) << nlo[i]);
#else
      m[i] = 0;
      for (int j = i; j < n; j += h)
        m[i] |= int((x >> j) & 1) << (j / h);
#endif
    }
    for (int i = 0; i < h; i++) {
      q[i] = model.P[model.id(i, m[i], m[model.son[i]])];
      sum += q[i];
    }
  }
  int prev(int p, int r) const {
    int s = model.son[r], a = model.par[r], z = m[r] ^ (1 << (p / h));
    return sum - q[r] - q[a] + model.P[model.id(r, z, m[s])] + model.P[model.id(a, m[a], z)];
  }
};

// Enumerate packed shapes for one half of the residues.
struct Axis {
  struct Part {
    U mask;
    Count key, mapped;
  };
  vector<Part> byRank[MAX_N + 1];
  vector<Count> lookup;
  Count radix = 1, size = 0;
  void make(vector<int> ids) {
    U positions = 0;
    for (int r : ids) {
      for (int p = r; p < n; p += h)
        positions |= bit(p);
      int len = 1 + (n - 1 - r) / h;
      check(uint64_t(radix) * (len + 1) < UINT_MAX);
      radix *= len + 1;
    }
    lookup.assign(radix, UINT_MAX);
    for (Count i = 0; i < radix; i++) {
      Count x = i;
      U mask = 0;
      for (int r : ids) {
        int len = 1 + (n - 1 - r) / h, k = x % (len + 1);
        x /= len + 1;
        for (int j = 0; j < k; j++)
          mask |= bit(r + h * j);
      }
      if ((mask >> g) & positions & ~mask)
        continue;
      lookup[i] = size;
      byRank[pc(mask)].push_back({mask, i, size++});
    }
    check(size && lookup[0] == 0);
  }
};
// Forward calculation. For h=11 there are eleven five-bit charges and
// nine high bits of F+1. Zero denotes a missing predecessor. The weighted
// maximum F_P uses a separate signed integer array.
struct Envelope {
  Axis low, high;
  size_t keep = 0;
  vector<Q> value;
  vector<int> adjusted;
  vector<Count> highOffset;
  vector<int> lengths;
  U chains[MAX_N][MAX_N] = {};
  U prefix[MAX_N][MAX_N][MAX_N + 1] = {};
  static unsigned upper(Q word) { return unsigned(word >> boundShift); }
  Count indexOf(Q key) const {
    Count a = low.lookup[key % low.radix], b = highOffset[key / low.radix];
    check(a != UINT_MAX && b != UINT_MAX);
    return a + b;
  }
  Q read(Q key) const { return value[indexOf(key)]; }
#ifdef PRICEGPU
  void cudaDP(bool cross) {
    check(h == 11 && steps == vector<int>({9, 4, 1}) && g > 11 && g <= 32);
    rowgpu::Parameters par{};
    par.n = n;
    par.g = g;
    par.guard = model.guard;
    par.reweight = model.active;
    par.scale = model.scale;
    for (int r = 0; r < h; r++) {
      par.left[r] = model.par[r];
      par.right[r] = model.son[r];
      par.count[r] = weights[r] < low.radix;
      par.weight[r] = par.count[r] ? weights[r] : weights[r] / low.radix;
    }
    rowgpu::Axis left{}, right{};
    for (int j = 0; j < 2; j++) {
      auto &src = j ? high : low;
      auto &dst = j ? right : left;
      Count unit = j ? low.size : 1;
      for (int r = 0; r <= n; r++) {
        dst.start[r] = dst.items.size();
        const auto &items = src.byRank[r];
        dst.count[r] = items.size();
        for (auto y : items) {
          Q digits = 0;
          for (U z = y.mask & ~(y.mask >> h); z; z &= z - 1) {
            int i = fst(z);
            digits |= Q(1 + i / h) << (4 * (i % h));
          }
          dst.items.push_back(
              {Q(y.mask), digits, Count(y.mask >> 64), y.key, y.mapped * unit});
        }
      }
    }
    rowgpu::evaluate(par, model.price, left, right, low.lookup, highOffset, value, adjusted,
                     cross, keep);
    check(upper(value.back()) >= 1);
    cerr << "GPU initial upper " << constant + upper(value.back()) - 1 << endl;
    if (model.active)
      cerr << "adjusted upper " << constant + double(adjusted.back()) / model.scale << endl;
  }
#endif
  void make() {
    vector<int> order;
    U seen = 0;
    for (int i = 0; i < h; i++)
      for (int r = i; !(seen & bit(r)); r = (r + g) % h) {
        seen |= bit(r);
        order.push_back(r);
      }
    int cut = max(1, h / 2);
    low.make(vector<int>(order.begin(), order.begin() + cut));
    high.make(vector<int>(order.begin() + cut, order.end()));
    Q rows = 1;
    for (int r : order) {
      weights[r] = rows;
      rows *= 2 + (n - 1 - r) / h;
    }
    check(rows == Q(low.radix) * high.radix && rows - 1 <= rowmask);
    check(Q(low.size) * high.size < UINT_MAX);
    highOffset = high.lookup;
    for (auto &x : highOffset)
      if (x != UINT_MAX)
        x *= low.size;
    size_t cells = Q(low.size) * high.size;
#ifdef SPARSECARD
    keep = cells;
#endif
    value.resize(keep && !getenv("BOUND_VERIFY") ? 1 : cells);
    if (model.active)
      adjusted.resize(value.size());
    cerr << "abstract rows " << cells << " of " << rows << " storage " << 8 * cells << " time "
         << omp_get_wtime() - t0 << endl;
#ifdef PRICEGPU
    if (!getenv("BOUND_VERIFY")) {
      cudaDP(false);
      return;
    }
#endif
    for (int d : steps)
      for (int r = 0; r < d; r++) {
        U m = 0;
        for (int p = r; p < n; p += d) {
          m |= bit(p);
          prefix[d][r][1 + p / d] = m;
        }
        for (int p = r; p < n; p += d)
          chains[d][p] = m;
      }
    uint64_t good = 0;
    for (int rank = 0; rank <= n; rank++) {
      // Split each cross-product of digit classes into small slabs.
      struct Slab {
        int r;
        Count a, b;
      };
      vector<Slab> tasks;
      for (int s = 0; s <= rank; s++) {
        auto &left = low.byRank[rank - s];
        auto &right = high.byRank[s];
        if (left.empty() || right.empty())
          continue;
        Count batch = max(1, 4096 / int(left.size()));
        for (Count j = 0; j < right.size(); j += batch)
          tasks.push_back({s, j, min(Count(right.size()), j + batch)});
      }
#pragma omp parallel for schedule(dynamic, 1) reduction(+ : good)
      for (int k = 0; k < int(tasks.size()); k++) {
        auto [s, j0, j1] = tasks[k];
        const auto &left = low.byRank[rank - s];
        for (Count j = j0; j < j1; j++) {
          auto y = high.byRank[s][j];
          Count base = y.mapped * low.size;
          for (auto x : left) {
            U m = x.mask | y.mask;
            if ((m >> g) & ~m)
              continue;
            if (model.guard && ((m >> model.guard) & ~m))
              continue;
            // No leading order is needed for the bound. Keeping just g
            // lets one relaxation serve several sets of leading gaps.
            good++;
            int cost[11] = {}, p[11];
            U tips = m & ~(m >> h);
            int counts[11] = {};
            if (model.active)
              for (U z = tips; z; z &= z - 1) {
                int i = fst(z);
                counts[i % h] = 1 + i / h;
              }
            for (int r = 0; r < h; r++)
              p[r] = -1;
            for (U z = tips; z; z &= z - 1) {
              int i = fst(z);
              p[i % h] = i;
            }
            for (int d : steps) {
              for (int r = 0; r < h; r++)
                if (p[r] >= 0) {
                  int i = p[r];
                  U subset = chains[d][i] & m;
                  int a = pc(subset & (bit(i) - 1));
                  cost[r] += max(0, i / d - 1) - max(0, a - 1);
                  p[r] = i % d + d * (pc(subset) - 1);
                }
              if (d != 1) {
                U after = 0;
                for (int r = 0; r < d; r++)
                  after |= prefix[d][r][pc(m & chains[d][r])];
                m = after;
              }
            }
            int best = rank ? -1 : 0;
            int priced = rank ? -Prices::inf : 0;
            Q packed = 0;
            for (U z = tips; z; z &= z - 1) {
              int r = fst(z) % h;
              Q w = weights[r];
              check(0 <= cost[r] && cost[r] < 32);
              packed |= Q(cost[r]) << (5 * r);
              Count a = x.mapped, b = base;
              if (w < low.radix)
                a = low.lookup[x.key - w];
              else
                b = highOffset[y.key - w / low.radix];
              if (a == UINT_MAX || b == UINT_MAX)
                continue;
              int prev = int(upper(value[a + b])) - 1;
              if (prev >= 0) {
                best = max(best, prev + cost[r]);
                if (model.active) {
                  int u =
                      Prices::index(r, counts[r], counts[model.par[r]], counts[model.son[r]]);
                  int correction = model.price[u];
                  check(correction < Prices::inf);
                  priced = max(priced, adjusted[a + b] + cost[r] * model.scale - correction);
                }
              }
            }
            check(best >= 0 && Q(best + 1) < (Q(1) << (64 - boundShift)));
            value[base + x.mapped] = packed | (Q(best + 1) << boundShift);
            if (model.active)
              adjusted[base + x.mapped] = priced;
          }
        }
      }
      if (rank % 10 == 0)
        cerr << "abstract rank " << rank << " cumulative " << good << " time "
             << omp_get_wtime() - t0 << endl;
    }
    cerr << "usable rows " << good << " initial upper " << constant + upper(value.back()) - 1
         << " time " << omp_get_wtime() - t0 << endl;
    if (model.active)
      cerr << "adjusted upper " << constant + double(adjusted.back()) / model.scale << endl;
#ifdef PRICEGPU
    cudaDP(true);
#endif
  }
};
static Envelope env;
// Two-word state with the whole mask, its projected address and a
// signed suffix score biased by 4096. Fields are checked on insertion.
struct Item {
  Q lo, aux;
  Item() = default;
  Item(U m, Q k, int v) : lo(m), aux(k | (Q(m >> 64) << 35) | (Q(v + 4096) << 51)) {
    check(k <= rowmask && v >= -4096 && v < 4096);
  }
  U mask() const { return U(lo) | (U((aux >> 35) & 65535) << 64); }
  Q key() const { return aux & rowmask; }
  int score() const { return int(aux >> 51) - 4096; }
};

struct Frontier {
  static constexpr int b = 14, block = 1 << b;
  vector<unique_ptr<Item[]>> items;

  vector<Count> slots;
  Count size = 0;
  Item &operator[](Count i) { return items[i >> b][i & (block - 1)]; }

  size_t hash(U m) const {
    Q v = Q(m) ^ Q(m >> 64) * 0x94d049bb133111ebULL;
    v ^= v >> 29;
    v *= 0x9e3779b97f4a7c15ULL;
    v ^= v >> 32;
    return size_t(v) & (slots.size() - 1);
  }
  void rebuild(size_t cap) {
    size_t s = 16;
    while (s < cap)
      s *= 2;
    slots.assign(s, 0);
    for (Count i = 0; i < size; i++) {
      size_t j = hash((*this)[i].mask());
      while (slots[j])
        j = (j + 1) & (s - 1);
      slots[j] = i + 1;
    }
  }
  void reset() {
    size = 0;
    fill(slots.begin(), slots.end(), 0);
  }
  void add(U m, Q key, int score) {
    if (3ULL * size >= 2 * slots.size())
      rebuild(3ULL * size);
    size_t s = hash(m);
    while (slots[s]) {
      Count i = slots[s] - 1;
      auto &old = (*this)[i];
      if (old.mask() == m) {
        check(old.key() == key);
        if (score > old.score()) {
          old = Item(m, key, score);
        }
        return;
      }
      s = (s + 1) & (slots.size() - 1);
    }
    check(size < UINT_MAX);
    if ((size >> b) == items.size()) {
      items.emplace_back(new Item[block]);
    }
    slots[s] = size + 1;
    (*this)[size] = Item(m, key, score);

    size++;
  }
};
static int removedGapCost;
static vector<pair<int, U>> forced;
// A pair (d,mask) in forced forbids removing p in mask while p+d
// is present. Positive d handles gap order, negative d the exchange rule.
static void configure(U leading) {
  lead = leading;
  removedGapCost = 0;
  last = 0;
  forced.clear();
  fill(need, need + n, U(0));
  fill(nonhead, nonhead + n, U(0));
  fill(headsTo, headsTo + n, U(0));
  U blocked[MAX_N] = {}, touched = 0;
  blocked[g] = full;
  for (U t = lead; t; t &= t - 1) {
    int d = fst(t);
    check(d > g && d < n && 2 * d >= n && n - d <= g);
    removedGapCost += n - d;
    for (int p = 0; p + d < n; p++) {
      int j = p + d;
      touched |= bit(p) | bit(j % g);
      if (2 * g >= n)
        blocked[d] |= bit(p);
      else {
        check(j + g >= n);
        need[j % g] |= bit(p);
        headsTo[p] |= bit(j % g);
        blocked[d] |= bit(p);
      }
    }
  }
  for (int p = g; p < n; p++) {
    nonhead[p % g] |= bit(p);
    if (p + g >= n)
      last |= bit(p);
  }
  // Each pair below enforces increasing rank from right to left.
  // A first-chain column excluded here is left entirely unconstrained.
  {
    int prev[MAX_N];
    fill(prev, prev + n, -1);
    for (int i = 0; i < g; i++) {
      if (touched & bit(i))
        continue;
      int j = prev[i % h];
      if (j >= 0 && (n - 1 - i) / g == (n - 1 - j) / g) {
        int diff = i - j;
        U group = 0;
        for (int p = i; p < n; p += g)
          group |= bit(p);
        bool found = false;
        for (auto &[d, slot] : forced)
          if (d == -diff) {
            slot |= group;
            found = true;
          }
        if (!found)
          forced.push_back({-diff, group});
      }
      prev[i % h] = i;
    }
  }
  for (int d = 1; d < n; d++)
    if (blocked[d])
      forced.push_back({d, blocked[d]});
}
static void solve(int goal, U leading) {
  configure(leading);
  if (model.guard)
    check(lead & bit(model.guard));
  U table = lead | bit(g) | bit(h);
  for (int d : steps)
    table |= bit(d);
  int floor = goal - constant - removedGapCost;
#ifdef SPARSECARD
  rowgpu::Reverse cfg{};
  auto mask = [](U v) { return rowgpu::Mask{Q(v), Count(v >> 64)}; };
  check(g <= 32 && h == 11);
  for (int j = 0; j < g; j++) {
    U v = 0;
    for (int p = j; p < n; p += g)
      v |= bit(p);
    cfg.chain[j] = mask(v);
    cfg.need[j] = mask(need[j]);
    cfg.tail[j] = mask(nonhead[j]);
  }
  for (int p = 0; p < n; p++) {
    U v = 0;
    for (auto [d, m] : forced)
      if (m & bit(p)) {
        if (p + d >= 0 && p + d < n)
          v |= bit(p + d);
      }
    cfg.denied[p] = mask(v);
    cfg.targets[p] = Count(headsTo[p]);
  }
  cfg.full = mask(full);
  Q limit = getenv("CAP") ? strtoull(getenv("CAP"), nullptr, 10) : 5000000;
  check(0 < limit && limit <= 600000000);
  cfg.cap = limit;
  while ((1ULL << cfg.shift) < env.low.radix)
    cfg.shift++;
  check(cfg.shift < 31);
  cfg.row = Q(env.low.radix - 1) | (Q(env.high.radix - 1) << cfg.shift);
  check(cfg.row <= rowmask);
  for (int j = 0; j < h; j++) {
    cfg.weight[j] =
        weights[j] < env.low.radix ? weights[j] : (weights[j] / env.low.radix) << cfg.shift;
    cfg.len[j] = model.len[j];
    cfg.offset[j] = model.base[j];
  }
  cfg.floor = floor;

  int v = rowgpu::solve(cfg, model.P);
  if (v == INT_MIN) {
    cout << "< " << goal << " " << fmt(table) << endl;
    return;
  }
  check(v >= floor);
  int result = v + constant + removedGapCost;
  cout << result << " " << fmt(table) << endl;

#else
  Frontier cur, next;

  cur.add(full, Q(env.low.radix) * env.high.radix - 1, 0);
  Q count = 0, tries = 0;
  int peak = 0;
  double start = omp_get_wtime();
  // Remove the current maximum rank and apply both prefix bounds.
  for (int r = n; r >= 1; r--) {
    next.reset();
    count += cur.size;
    peak = max(peak, int(cur.size));
    for (Count i = 0; i < cur.size; i++) {
      auto it = cur[i];
      U m = it.mask(), avail = m;
      for (auto [d, mask] : forced)
        avail &= ~(mask & (d < 0 ? (m << -d) : (m >> d)));
      auto key = it.key(), row = env.read(key);
      Shapes shapes;
      if (model.active)
        shapes.extract(m);
      for (U todo = avail; todo; todo &= todo - 1) {
        int p = fst(todo), a = p % h;
        tries++;
        int add = int((row >> (5 * a)) & 31) - max(0, pc(before[p] & m) - 1);
        for (U z = headsTo[p]; z; z &= z - 1) {
          int j = fst(z);
          if (!(need[j] & ~m)) {
            check(!(last & nonhead[j] & m));
            add -= pc(nonhead[j] & m);
          }
        }
        auto k = key - weights[a];
        Count idx = env.indexOf(k);
        int best = int(env.upper(env.value[idx])) - 1;
        check(best >= 0);
        int value = it.score() + add;
        if (best + value < floor)
          continue;
        if (model.active &&
            env.adjusted[idx] + shapes.prev(p, a) < (floor - value) * model.scale)
          continue;
        next.add(m ^ bit(p), k, value);
      }
    }

    cerr << "rank " << r << " current " << cur.size << " next " << next.size << " total "
         << count << " tests " << tries << " peak " << peak << " elapsed "
         << omp_get_wtime() - start << endl;

    if (!next.size) {
      cout << "< " << goal << " " << fmt(table) << endl;
      return;
    }

    swap(cur, next);
  }
  check(cur.size == 1 && cur[0].mask() == 0);
  int result = cur[0].score() + constant + removedGapCost;
  check(result >= goal);
  cout << result << " " << fmt(table) << endl;
#endif
}
int main(int argc, char **argv) {
  check(argc == 8);
  t0 = omp_get_wtime();
  n = atoi(argv[2]);
  g = atoi(argv[3]);
  h = atoi(argv[4]);
  check(1 <= h && h <= 11 && h < g && g < n && 48 <= n && n <= 74);
  check(string(argv[1]) == "0");
  int goal;
  int prev = h;
  for (int i = 5; i < argc; i++) {
    int d = atoi(argv[i]);
    check(0 < d && d < prev);
    steps.push_back(d);
    prev = d;
  }
  check(prev == 1);
  full = bit(n) - 1;
  for (int p = 0; p < n; p++) {
    constant += p / g + p / h;
    for (int j = p - h; j >= 0; j -= h)
      before[p] |= bit(j);
  }
  for (int d : steps)
    constant += n - d;

  boundShift = 5 * h;
  if (getenv("PRICES")) {
    model.load(getenv("PRICES"), n, g, h);
    for (int i = 0; i < n; i++) {
      shapeMask[i % h] |= bit(i);
      nlo[i % h] += i < 64;
    }
  }
  check((g == 26 && h == 9 && steps == vector<int>({7, 4, 1})) ||
        ((g == 21 || g == 30 || g == 32) && h == 11 && steps == vector<int>({9, 4, 1})));
  env.make();
  {
    string s;
    while (cin >> goal >> s) {
      check(0 <= goal && goal <= 200000);
      solve(goal, s == "-" ? 0 : parse(s));
    }
  }
}
