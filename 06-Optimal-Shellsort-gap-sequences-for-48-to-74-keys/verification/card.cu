// CUDA reverse recurrence for bounded.cpp. The forward table is retained
// on the card. Every occupied hash slot encodes an entire edge from a
// read-only parent array, so equality can always be tested exactly.
#ifndef SPARSECARD
#define SPARSECARD
#endif
#include "pricegpu.cu"

#include <algorithm>
#include <climits>
namespace rowgpu {
using Address = unsigned long long;
static __constant__ Reverse q;
static __device__ bool hits(Mask m, Mask t) { return (m.lo & t.lo) || (m.hi & t.hi); }
static __device__ bool contained(Mask m, Mask t) { return !(~m.lo & t.lo) && !(~m.hi & t.hi); }
static __device__ Mask drop(Mask m, int i) {
  if (i < 64)
    m.lo ^= Key(1) << i;
  else
    m.hi ^= 1u << (i - 64);
  return m;
}
static __device__ Id hashkey(Mask m) {
  Key v = m.lo ^ Key(m.hi) * 0x94d049bb133111ebULL;
  v ^= v >> 29;
  v *= 0x9e3779b97f4a7c15ULL;
  v ^= v >> 32;
  return Id(v);
}
struct alignas(16) State {
  Key lo, aux;
  __device__ Mask mask() const { return {lo, Id((aux >> 35) & 65535)}; }
  __device__ Key key() const { return aux & ((Key(1) << 35) - 1); }
  __device__ int score() const { return int(aux >> 51) - 4096; }
};
static __device__ Mask fromEdge(Address link, const State *states) {
  return drop(states[Id(link >> 8)].mask(), int(link & 255) - 1);
}
// Occupancy is monotone. Once nonzero, every version of a slot has
// the same full child mask. The parent is read only throughout the kernel.
static __device__ void retain(Address *cells, Id cap, Mask next, int score, Id i, int pos,
                              const State *data, Id *failure) {
  if (score < -4096 || score > 4095) {
    record(failure, 1);
    return;
  }
  Id v = hashkey(next), index = __umulhi(v, cap), tag = v & 255;
  Address link =
      (Address(score + 32768) << 48) | (Address(tag) << 40) | (Address(i) << 8) | (pos + 1);
  for (Id j = 0; j < 2048; j++) {
    if (j == 16 && atomicAdd(failure + 1, 0u))
      return;
    Address old = atomicCAS(cells + index, 0ULL, link);
    if (!old)
      return;
    if (((old >> 40) & 255) == tag) {
      Mask seen = fromEdge(old, data);
      if (seen.lo == next.lo && seen.hi == next.hi) {
        if (link > old)
          atomicMax(cells + index, link);
        return;
      }
    }
    if (++index == cap)
      index = 0;
  }
  // At high load or on exceptionally long clusters replay this layer
  // with more slots or fail. A partial layer is never used.
  record(failure + 1, 1);
}
static __device__ int getshape(Mask m, int r) {
  Key lo = m.lo >> r;
  if (r)
    lo |= Key(m.hi) << (64 - r);
  return (lo & 1) | ((lo >> 10) & 2) | ((lo >> 20) & 4) | ((lo >> 30) & 8) |
         ((lo >> 40) & 16) | ((lo >> 50) & 32) | (((m.hi >> 2) >> r & 1) << 6) |
         (((m.hi >> 13) >> r & 1) << 7);
}
static __device__ Id address(Key key, const Id *low, const Id *high) {
  return rowid(Id(key) & ((1u << q.shift) - 1), Id(key >> q.shift), low, high);
}
static constexpr Id W = 0xffffffffu;
static __global__ void advance(const State *data, Id count, Address *cells, Id cap,
                               const Id *low, const Id *high, const Key *value,
                               const int *adjusted, const int *potential, Id *failure) {
  int lane = threadIdx.x % 32;
  for (Id i = blockIdx.x * (blockDim.x / 32) + threadIdx.x / 32; i < count;
       i += gridDim.x * (blockDim.x / 32)) {
    if (__shfl_sync(W, lane ? 0 : atomicAdd(failure + 1, 0u), 0))
      return;
    State st = data[i];
    Mask m = st.mask();
    // A g-chain is sorted, hence only its highest set bit is eligible.
    Mask t = q.chain[lane];
    Id top = m.hi & t.hi;
    int pos = top ? 95 - __clz(top) : 63 - __clzll(m.lo & t.lo);
    bool active = pos >= 0 && !hits(m, q.denied[max(pos, 0)]);
    int r = max(pos, 0) % 11;
    int prior = 0;
    if (p.reweight) {
      int a = p.left[r], s = p.right[r];
      int z = lane < 11 ? getshape(m, lane) : 0;
      int next = __shfl_sync(W, z, p.right[lane % 11]);
      int part =
          lane < 11 ? potential[q.offset[lane] + (z << q.len[p.right[lane]]) + next] : 0;
      int sum = part;
#pragma unroll
      for (int j = 16; j; j >>= 1)
        sum += __shfl_xor_sync(W, sum, j);
      int x = __shfl_sync(W, z, r) ^ (1 << (max(pos, 0) / 11));
      int y = __shfl_sync(W, z, a), w = __shfl_sync(W, z, s);
      int l = __shfl_sync(W, part, a), u = __shfl_sync(W, part, r);
      if (active)
        prior = sum - l - u + potential[q.offset[a] + (y << q.len[r]) + x] +
                potential[q.offset[r] + (x << q.len[s]) + w];
    }
    if (!active)
      continue;
    Key key = st.key();
    Id where = address(key, low, high);
    if (where == ~Id(0)) {
      record(failure, 3);
      continue;
    }
    Key row = value[where];
    int cents = int((row >> (5 * r)) & 31);
    int loss = max(0, __popc(getshape(m, r) & ((1u << (pos / 11)) - 1)) - 1);
    for (Id z = q.targets[pos]; z; z &= z - 1) {
      int j = __ffs(z) - 1;
      if (contained(m, q.need[j]))
        loss += size(m, q.tail[j]);
    }
    int score = st.score() + cents - loss;
    Key pred = key - q.weight[r];
    Id idx = address(pred, low, high);
    if (idx == ~Id(0)) {
      record(failure, 4);
      continue;
    }
    if (p.reweight && adjusted[idx] + prior < (q.floor - score) * p.scale)
      continue;
    int best = int(value[idx] >> 55) - 1;
    if (best < 0) {
      record(failure, 2);
      continue;
    }
    if (score + best < q.floor)
      continue;
    retain(cells, cap, drop(m, pos), score, i, pos, data, failure);
  }
}
static __global__ void compact(const Address *cells, Id cap, const State *data, State *result,
                               Id *count) {
  for (Id k = blockIdx.x * blockDim.x + threadIdx.x; k < cap; k += blockDim.x * gridDim.x) {
    Address v = cells[k];
    Id group = __activemask(), live = __ballot_sync(group, v != 0);
    Id start = 0;
    int first = __ffs(group) - 1, lane = threadIdx.x % 32;
    if (lane == first && live)
      start = atomicAdd(count, __popc(live));
    start = __shfl_sync(group, start, first);
    if (!v)
      continue;
    Id i = start + __popc(live & ((1u << lane) - 1));
    if (i >= q.cap)
      continue; // checked by caller
    Mask next = fromEdge(v, data);
    int pos = int(v & 255) - 1;
    Key key = data[Id(v >> 8)].key() - q.weight[pos % 11];
    // The edge score is biased by 32768, the packed state by 4096.
    result[i] = {next.lo, key | (Key(next.hi) << 35) | (((v >> 48) - 28672) << 51)};
  }
}
// Returns the variable contribution or INT_MIN for an empty layer.
int solve(const Reverse &s, const std::vector<int> &P) {
  auto start = std::chrono::steady_clock::now();
  ck(cudaMemcpyToSymbol(q, &s, sizeof(s)));
  int n = fixedPar.n;
  if (!s.cap || s.cap > 600000000 || s.shift > 30)
    abort();
  State first{s.full.lo, s.row | (Key(s.full.hi) << 35) | (Key(4096) << 51)};
  State *cur = allocate<State>(s.cap), *next = allocate<State>(s.cap);
  ck(cudaMemcpy(cur, &first, sizeof(first), cudaMemcpyHostToDevice));
  const Id maxSize = 4096 + Id(8ULL * s.cap / 5);
  Address *cells = allocate<Address>(maxSize);

  auto pot = send(P);
  Id *failure = allocate<Id>(3);
  Id len = 1, peak = 0;
  Key total = 0;
  int best = INT_MIN;
  for (int r = n; r > 0; r--) {
    peak = std::max(peak, len);
    total += len;
    Id maxBlocks = 8192;
    Id cap = std::min(
        maxSize, Id(std::min<Key>((len < 2500000 ? 10ULL : 5ULL) * len + 65536, UINT_MAX)));
    Id stats[3] = {};
    for (;;) {
      ck(cudaMemset(cells, 0, 8ULL * cap));
      ck(cudaMemset(failure, 0, 3 * sizeof(Id)));
      advance<<<std::min(maxBlocks, (len + 3) / 4), 128>>>(
          cur, len, cells, cap, fixedLow, fixedHigh, fixedValue, fixedAdj, pot, failure);
      ck(cudaPeekAtLastError());
      ck(cudaMemcpy(stats, failure, 3 * sizeof(Id), cudaMemcpyDeviceToHost));
      if (stats[0]) {
        fprintf(stderr, "broken sparse edge %u\n", stats[0]);
        abort();
      }
      if (!stats[1])
        break;
      if (cap == maxSize) {
        fprintf(stderr, "GPU hash capacity exceeded\n");
        abort();
      }
      cap = std::min(maxSize, cap * 2);
    }
    compact<<<std::min(maxBlocks, (cap + 127) / 128), 128>>>(cells, cap, cur, next,
                                                             failure + 2);
    ck(cudaPeekAtLastError());
    ck(cudaMemcpy(stats, failure, 3 * sizeof(Id), cudaMemcpyDeviceToHost));
    {
      double secs =
          std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
      fprintf(stderr, "rank %d current %u next %u total %llu peak %u elapsed %.5g\n", r, len,
              stats[2], (unsigned long long)total, peak, secs);
    }
    len = stats[2];
    if (len > s.cap) {
      fprintf(stderr, "GPU state capacity exceeded\n");
      abort();
    }
    if (!len)
      break;

    std::swap(cur, next);
  }
  if (len) {
    if (len != 1)
      abort();
    State end{};
    ck(cudaMemcpy(&end, cur, sizeof(end), cudaMemcpyDeviceToHost));
    if (end.lo || (end.aux & ((Key(1) << 51) - 1)))
      abort();
    best = int(end.aux >> 51) - 4096;
  }
  for (void *ptr : {(void *)cur, (void *)next, (void *)cells, (void *)failure, (void *)pot})
    if (ptr)
      ck(cudaFree(ptr));
  return best;
}
} // namespace rowgpu
