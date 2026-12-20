CXX ?= g++
CXXFLAGS ?= -O3 -std=c++17
OPENMP ?= -fopenmp
CUDA ?= /usr/local/cuda
ARCH ?= sm_86
BUILDDIR ?= build
export TMPDIR := $(abspath $(BUILDDIR))
export CUDA_CACHE_PATH := $(TMPDIR)/cuda
.PHONY: all cuda
all: $(BUILDDIR)/check $(BUILDDIR)/bounded
cuda: all $(BUILDDIR)/mapcard
$(BUILDDIR):
	mkdir -p $@
$(BUILDDIR)/check: check.cpp | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $< -o $@
$(BUILDDIR)/bounded: bounded.cpp core.h prices.hpp | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@
$(BUILDDIR)/mapcard.o: card.cu pricegpu.cu pricegpu.h rowmap.cuh | $(BUILDDIR)
	$(CUDA)/bin/nvcc -std=c++17 -O3 -arch=$(ARCH) -c $< -o $@
$(BUILDDIR)/mapcard: bounded.cpp core.h prices.hpp pricegpu.h $(BUILDDIR)/mapcard.o | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $(OPENMP) -DPRICEGPU -DSPARSECARD $< $(BUILDDIR)/mapcard.o -L$(CUDA)/lib64 -lcudart -ldl -o $@

$(BUILDDIR)/cover: cover.cpp | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $< -o $@
$(BUILDDIR)/intervals: intervals.cpp | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $< -o $@
$(BUILDDIR)/triples: triples.cpp prices.hpp core.h | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@
$(BUILDDIR)/direct: direct.cpp | $(BUILDDIR)
	$(CXX) $(CXXFLAGS) $(OPENMP) $< -o $@
