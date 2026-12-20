#pragma once
#include <algorithm>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
#if defined(__BMI2__) || defined(__BMI__)
#include <immintrin.h>
#endif
using namespace std;
using U = __uint128_t;
constexpr int MAX_N = 80;
inline int popbits(U u) { return __builtin_popcountll(u) + __builtin_popcountll(u >> 64); }
inline int firstbit(U u) {
  return uint64_t(u) ? __builtin_ctzll(u) : 64 + __builtin_ctzll(u >> 64);
}
inline int highgap(U u) {
  return (u >> 64) ? 127 - __builtin_clzll(u >> 64) : 63 - __builtin_clzll(u);
}
inline U gapbit(int q) { return U(1) << q; }
U parse(string s) {
  for (char &c : s)
    if (c == ',')
      c = ' ';
  istringstream in(s);
  U g = 0;
  for (int h; in >> h;) {
    if (h < 1 || h >= MAX_N || (g & gapbit(h)))
      abort();
    g |= gapbit(h);
  }
  if (!in.eof())
    abort();
  return g;
}
string fmt(U g) {
  string s;
  while (g) {
    int d = highgap(g);
    s = to_string(d) + (s.empty() ? "" : "," + s);
    g ^= gapbit(d);
  }
  return s;
}
