// Interface between the CPU sparse search and the optional CUDA
// implementation of its abstract DP. This kernel is for (g,11,9,4,1).
#pragma once
#include <cstdint>
#include <cstddef>
#include <vector>
namespace rowgpu {
using Key = uint64_t;
using Id = uint32_t;
struct Mask {
  Key lo;
  Id hi;
};
struct Shape {
  Key lo, digits;
  Id hi, key, offset;
};
struct Axis {
  std::vector<Shape> items;
  Id count[81], start[81];
};
struct Parameters {
  int n, g, guard, scale, reweight;
  int left[11], right[11];
  Id radix, weight[11], count[11];
};
void evaluate(const Parameters &, const int *, const Axis &, const Axis &,
              const std::vector<Id> &, const std::vector<Id> &, std::vector<Key> &,
              std::vector<int> &, bool cross, size_t keep = 0);
struct Reverse {
  Mask denied[80], chain[32], need[32], tail[32], full;
  Id targets[80];
  int len[11], offset[11];
  Key weight[11], row;
  Id shift, cap;
  int floor;
};
int solve(const Reverse &, const std::vector<int> &);
} // namespace rowgpu
