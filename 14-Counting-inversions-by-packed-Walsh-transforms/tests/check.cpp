// Test harness only. The proof uses Lean's kernel, independently of these traces.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>

using W = __uint128_t;
using Sequence = std::vector<W>;

static void ensure(bool ok) {
  if (!ok) throw std::runtime_error("failed test or machine constraint");
}

struct Machine {
  W n, K, N, width, s, limit;
  std::array<Sequence, 32> m;
  W time, largest;

  explicit Machine(W size) : n(size), K(std::max<W>(1, std::bit_width(std::uint64_t(n)))),
      N(W(1) << K), width(16*(K+1)), s(16*N),
      limit(width < 128 ? (W(1) << width) - 1 : std::numeric_limits<W>::max()) {
    ensure(K <= 15 && 32*s - 1 <= limit);
    for (unsigned i=0; i<=10; ++i) m[i].resize(s);
    m[30].resize(1);
  }

  W word(W x) const { ensure(x <= limit); return x; }
  W add(W x, W y) const { ensure(x <= limit-y); return x+y; }
  W sub(W x, W y) const { return x < y ? 0 : x-y; }
  W mul(W x, W y) const { ensure(!y || x <= limit/y); return x*y; }
  W divv(W x, W y) const { ensure(y); return x/y; }
  W rem(W x, W y) const { ensure(y); return x%y; }
  W left(W x, W y) const {
    ensure(y < width && y < 128 && x <= (limit >> y));
    return x << y;
  }
  W right(W x, W y) const { ensure(y < width && y < 128); return x >> y; }
  W lt(W x, W y) const { return x < y; }

  W& at(unsigned b, W i) {
    ensure(b < 32 && i < s && i < m[b].size());
    largest = std::max(i, largest);
    return m[b][i];
  }

  W run(const Sequence& xs) {
    ensure(xs.size() == n);
    time = largest = 0;
    for (auto& v : m) std::fill(v.begin(), v.end(), 0);
    std::copy(xs.begin(), xs.end(), m[0].begin());
    const W r0 = n;
#include "program.inc"
    // Everything below is checked independently of the translated program.
    W packet = 1;
    while ((packet+2)*(packet+2) <= K+3) ++packet;
    ensure(time <= 4400*N*packet &&
           time*time <= (8800*(n+1))*(8800*(n+1))*K);
    ensure(std::equal(xs.begin(), xs.end(), m[0].begin()));
    const W result = at(1,0);
    time = largest = 0;
    for (auto& v : m) std::fill(v.begin(), v.end(), 0);
    std::copy(xs.begin(), xs.end(), m[0].begin());
#include "vector.inc"
    ensure(time <= 700*K*N && at(1,0) == result);
    ensure(std::equal(xs.begin(), xs.end(), m[0].begin()));
    return result;
  }
};

static W direct(Machine& ram, const Sequence& xs) {
  W result = 0;
  for (std::size_t i=0; i<xs.size(); ++i) {
    W ending = 0;
    for (std::size_t j=0; j<i; ++j) ending += xs[j] > xs[i];
    ensure(ram.at(9,i) == ending);
    result += ending;
  }
  for (W i=xs.size(); i<ram.N; ++i) ensure(ram.at(9,i) == 0);
  return result;
}

int main() {
  std::uint64_t total = 0, structured = 0;
  for (W n=0; n<=9; ++n) {
    Sequence xs(n);
    std::iota(xs.begin(), xs.end(), 0);
    Machine ram(n);
    do {
      const W result = ram.run(xs);
      ensure(result == direct(ram, xs));
      ++total;
    } while (std::next_permutation(xs.begin(), xs.end()));
  }
  std::cout << "Checked both programs on all " << total << " permutations through size 9.\n" << std::flush;
  std::mt19937_64 rng(271828);
  for (W n : {10, 15, 16, 17, 30, 31, 32, 33, 63, 64, 65, 100, 127, 128,
              129, 255, 256, 257, 511, 512, 513, 1001, 2049, 4095, 4096, 4097,
              8191, 8192, 8193, 16385}) {
    Machine ram(n);
    Sequence xs(n);
    auto test = [&] {
      const W result = ram.run(xs);
      ensure(result == direct(ram, xs));
      ++structured;
    };
    std::iota(xs.begin(), xs.end(), 0);
    test();
    std::reverse(xs.begin(), xs.end());
    test();
    ensure(ram.at(1,0) == n*(n-1)/2);
    std::rotate(xs.begin(), xs.begin()+n/2, xs.end());
    test();
    for (W i=0; i<n; ++i) xs[i] = i%2 ? i/2 : n-1-i/2;
    test();
    for (W i=0; i<3; ++i) {
      std::shuffle(xs.begin(), xs.end(), rng);
      test();
    }
    if (n==32 || n==4096 || n==16385)
      std::cout << "n = " << std::uint64_t(n) << ", last vector trace " << std::uint64_t(ram.time) << " steps, "
                << "largest bank index " << std::uint64_t(ram.largest) << " of " << std::uint64_t(ram.s) << " cells.\n";
  }
  std::cout << "Checked " << structured << " structured and seeded cases.\n";
}
