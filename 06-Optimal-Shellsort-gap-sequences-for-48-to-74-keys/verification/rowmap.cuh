// Compact the projected height vectors using all of g-order. A row
// of the right axis determines required and forbidden bits on the
// left. Equal pairs of requirements use one common table of offsets.
// Included from pricegpu.cu inside namespace rowgpu.
#if defined(TWOCARD) || !defined(SPARSECARD)
#error "Use compact height indexing with the sparse one-gap search"
#endif
static __host__ __device__ inline Id rowid(Id x, Id y, const Id *low, const Id *high) {
  Id base = high[2 * y];
  if (base == ~Id(0))
    return ~Id(0);
  Id local = low[high[2 * y + 1] + x];
  return local == ~Id(0) ? local : base + local;
}
struct RowMap {
  std::vector<Id> offsets, blocks;
  size_t size = 0;
  using Wide = __uint128_t;
  static Wide mask(Shape x) { return x.lo | (Wide(x.hi) << 64); }
  const Axis &a, &b;
  RowMap(const Parameters &p, const Axis &l, const Axis &r, size_t sx, size_t sy)
      : blocks(2 * sy, ~Id(0)), a(l), b(r) {
    Wide xa = 0, xb = 0;
    for (auto v : a.items)
      xa |= mask(v);
    for (auto v : b.items)
      xb |= mask(v);
    if ((xa & xb) || (xa | xb) != (Wide(1) << p.n) - 1)
      abort();
    std::vector<Wide> required, excluded;
    std::vector<Id> widths;
    for (auto y : b.items) {
      Wide m = mask(y);
      Wide need = xa & (m >> p.g);
      Wide forbid = xa & ((xb & ~m) << p.g);
      size_t k = 0;
      while (k < required.size() && (required[k] != need || excluded[k] != forbid))
        ++k;
      if (k == required.size()) {
        if ((k + 1) * sx >= 0xffffffffULL)
          abort();
        required.push_back(need);
        excluded.push_back(forbid);
        offsets.resize((k + 1) * sx, ~Id(0));
        Id used = 0;
        for (auto x : a.items) {
          Wide u = mask(x);
          if ((need & ~u) || (forbid & u))
            continue;
          offsets[k * sx + x.key] = used++;
        }
        widths.push_back(used);
      }
      if (size + widths[k] >= 0xffffffffULL)
        abort();
      blocks[2 * y.key] = size;
      blocks[2 * y.key + 1] = k * sx;
      size += widths[k];
    }
    if (!size || rowid(sx - 1, sy - 1, offsets.data(), blocks.data()) != size - 1)
      abort();
    fprintf(stderr, "mapped %zu rows of %zu using %zu signatures and %zu offsets\n", size,
            a.items.size() * b.items.size(), widths.size(), offsets.size());
  }
  template <class T> void receiveRows(const T *device, std::vector<T> &host, bool cross) {
    if (!device)
      return;
    if (!cross) {
      if (host.size() != 1)
        abort();
      ck(cudaMemcpy(host.data(), device + size - 1, sizeof(T), cudaMemcpyDeviceToHost));
      return;
    }
    // Check every dense cell against the independent CPU enumeration.
    if (host.size() != a.items.size() * b.items.size())
      abort();
    std::vector<T> buf(size);
    ck(cudaMemcpy(buf.data(), device, size * sizeof(T), cudaMemcpyDeviceToHost));
    Id current = 0;
    for (auto y : b.items)
      for (auto x : a.items) {
        Id index = rowid(x.key, y.key, offsets.data(), blocks.data());
        if (index != ~Id(0) && index != current++)
          abort();
        T v = index == ~Id(0) ? 0 : buf[index];
        if (v != host[size_t(x.offset) + y.offset])
          abort();
      }
    if (current != size)
      abort();
    fprintf(stderr, "verified %zu entries of width %zu\n", host.size(), sizeof(T));
  }
};
