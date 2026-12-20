// Exact GPU recurrence for the abstract DP of bounded.cpp.
// BOUND_VERIFY=1 cross-checks the full arrays against CPU values.
#include "pricegpu.h"
#include <cuda_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <chrono>
namespace rowgpu {
static void ck(cudaError_t v) {
  if (v != cudaSuccess) {
    fprintf(stderr, "price kernel failure: %s\n", cudaGetErrorString(v));
    abort();
  }
}
static Key *fixedValue;
static int *fixedAdj;
static Id *fixedLow, *fixedHigh;
static Parameters fixedPar;
#include "rowmap.cuh"
static __device__ int size(Mask m, Mask z) {
  return __popcll(m.lo & z.lo) + __popc(m.hi & z.hi);
}
static __device__ Mask shifted(Mask m, int d) {
  if (d >= 64)
    return {m.hi >> (d - 64), 0};
  return {(m.lo >> d) | (Key(m.hi) << (64 - d)), Id(d < 32 ? m.hi >> d : 0)};
}
static __device__ bool invalid(Mask m, int d) {
  Mask before = shifted(m, d);
  return ((before.lo & ~m.lo) | (before.hi & ~m.hi)) != 0;
}
struct Tables {
  Mask smaller[3][80], top[2][9][21], all[2][9];
};
static __constant__ Parameters p;
static __constant__ Tables t;
static __device__ int digit(Key z, int d) { return z >> (4 * d) & 15; }
static __device__ void record(Id *status, int code) { atomicExch(status, code); }
struct Rectangle {
  Id start, len, other, count;
};
static __global__ void fillrank(const Rectangle *rects, int rank, const Shape *lhs,
                                const Shape *rhs, const Id *low, const Id *high,
                                const int *correction, Key *value, int *adjusted, Id *status) {
  auto b = rects[blockIdx.y];
  for (Key it = Key(blockIdx.x) * blockDim.x + threadIdx.x; it < b.count;
       it += Key(gridDim.x) * blockDim.x) {
    Id j = Id(it) / b.len;
    auto a = lhs[b.start + Id(it) - j * b.len], c = rhs[b.other + j];
    Id id = rowid(a.key, c.key, low, high);
    if (id == ~Id(0))
      continue;
    Mask m{a.lo | c.lo, a.hi | c.hi};
    if (invalid(m, p.g) || (p.guard && invalid(m, p.guard))) {
      value[id] = 0;
      if (p.reweight)
        adjusted[id] = 0;
      continue;
    }
    // Sort binary thresholds at gaps 9 and 4.
    Mask s{0, 0}, u{0, 0};
    Key counts = 0;
#pragma unroll
    for (int r = 0; r < 9; r++) {
      int n = size(m, t.all[0][r]);
      auto z = t.top[0][r][n];
      s.lo |= z.lo;
      s.hi |= z.hi;
      counts |= Key(n) << (4 * r);
    }
#pragma unroll
    for (int r = 0; r < 4; r++) {
      int n = size(s, t.all[1][r]);
      auto z = t.top[1][r][n];
      u.lo |= z.lo;
      u.hi |= z.hi;
      counts |= Key(n) << (36 + 5 * r);
    }
    Key shape = a.digits | c.digits;
    int best = rank ? -1 : 0, priced = rank ? -100000000 : 0;
    Key packed = 0;
#pragma unroll 1
    for (int r = 0; r < 11; r++) {
      int k = digit(shape, r);
      if (!k)
        continue;
      int x = r + (k - 1) * 11;
      int y = x % 9 + 9 * (digit(counts, x % 9) - 1);
      if (y < 0 || y >= p.n) {
        record(status, 1);
        return;
      }
      int z = y % 4 + 4 * (int((counts >> (36 + 5 * (y % 4))) & 31) - 1);
      if (z < 0 || z >= p.n) {
        record(status, 2);
        return;
      }
      int cost = max(0, x / 9 - 1) - max(0, size(m, t.smaller[0][x]) - 1) + max(0, y / 4 - 1) -
                 max(0, size(s, t.smaller[1][y]) - 1) + max(0, z - 1) -
                 max(0, size(u, t.smaller[2][z]) - 1);
      if (cost < 0 || cost >= 32) {
        record(status, 3);
        return;
      }
      packed |= Key(cost) << (5 * r);
      Id pred = p.count[r] ? rowid(a.key - p.weight[r], c.key, low, high)
                           : rowid(a.key, c.key - p.weight[r], low, high);
      if (pred == ~Id(0))
        continue;
      int prev = int(value[pred] >> 55) - 1;
      if (prev < 0)
        continue;
      best = max(best, prev + cost);
      if (p.reweight) {
        int l = digit(shape, p.left[r]), w = digit(shape, p.right[r]);
        int penalty = correction[((r * 9 + k) * 9 + l) * 9 + w];
        if (penalty >= 100000000) {
          record(status, 4);
          return;
        }
        priced = max(priced, adjusted[pred] + cost * p.scale - penalty);
      }
    }
    if (best < 0 || best >= 511) {
      record(status, 5);
      return;
    }
    value[id] = packed | (Key(best + 1) << 55);
    if (p.reweight)
      adjusted[id] = priced;
  }
}
template <class T> T *allocate(size_t n, const T *input = nullptr) {
  if (!n)
    return nullptr;
  T *out = nullptr;
  ck(cudaMalloc(&out, n * sizeof(T)));
  if (input)
    ck(cudaMemcpy(out, input, n * sizeof(T), cudaMemcpyHostToDevice));
  return out;
}
template <class T> T *send(const std::vector<T> &v) { return allocate(v.size(), v.data()); }
void evaluate(const Parameters &q, const int *correction, const Axis &a, const Axis &b,
              const std::vector<Id> &low, const std::vector<Id> &high, std::vector<Key> &value,
              std::vector<int> &adjusted, bool cross, size_t keep) {
  auto start = std::chrono::steady_clock::now();
  ck(cudaSetDeviceFlags(cudaDeviceScheduleBlockingSync));
  Tables tables{};
  for (int j = 0; j < 3; j++) {
    int gap = j == 0 ? 9 : j == 1 ? 4 : 1;
    for (int r = 0; r < gap; r++) {
      Mask m{};
      for (int i = r; i < q.n; i += gap) {
        tables.smaller[j][i] = m;
        if (i >= 64)
          m.hi |= 1u << (i - 64);
        else
          m.lo |= Key(1) << i;
        if (j < 2)
          tables.top[j][r][1 + i / gap] = m;
      }
      if (j < 2)
        tables.all[j][r] = m;
    }
  }
  ck(cudaMemcpyToSymbol(p, &q, sizeof(q)));
  ck(cudaMemcpyToSymbol(t, &tables, sizeof(tables)));
  if (!keep)
    abort();
  RowMap map(q, a, b, low.size(), high.size());
  size_t cells = map.size;
  Key *val = allocate<Key>(cells);
  int *adj = allocate<int>(q.reweight ? cells : 0);
  int *penalty = allocate(11 * 9 * 9 * 9, correction);
  auto l = send(map.offsets), h = send(map.blocks);
  auto x = send(a.items), y = send(b.items);
  Id err = 0;
  auto status = allocate(1, &err);
  // Only a single rank is active on the device. Each launch writes a
  // disjoint set of cells. The default stream orders successive ranks.
  std::vector<Rectangle> rects;
  Id first[82], mx[81] = {};
  for (int r = 0; r <= q.n; r++) {
    first[r] = rects.size();
    for (int i = 0; i <= r; i++) {
      Id n = a.count[i] * b.count[r - i];
      if (n) {
        rects.push_back({a.start[i], a.count[i], b.start[r - i], n});
        mx[r] = std::max(mx[r], n);
      }
    }
  }
  first[q.n + 1] = rects.size();
  auto rect = send(rects);
  for (int r = 0; r <= q.n; r++) {
    if (!mx[r])
      abort();
    int blocks = std::min<Id>(640, (mx[r] - 1) / 128 + 1);
    fillrank<<<dim3(blocks, first[r + 1] - first[r]), 128>>>(rect + first[r], r, x, y, l, h,
                                                             penalty, val, adj, status);
    ck(cudaPeekAtLastError());
  }
  ck(cudaMemcpy(&err, status, sizeof(Id), cudaMemcpyDeviceToHost));
  if (err) {
    fprintf(stderr, "invalid price kernel result %u\n", err);
    abort();
  }
  for (auto m : {(void *)rect, (void *)status, (void *)x, (void *)y, (void *)penalty})
    ck(cudaFree(m));
  if (keep) {
    fixedValue = val;
    fixedAdj = adj;
    fixedLow = l;
    fixedHigh = h;
    fixedPar = q;
  } else {
    ck(cudaFree(l));
    ck(cudaFree(h));
  }
  map.receiveRows(val, value, cross);
  map.receiveRows(adj, adjusted, cross);
  double secs =
      std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
  fprintf(stderr, "computed %zu GPU rows in %g seconds\n", cells, secs);
}
} // namespace rowgpu
