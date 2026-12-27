# The default target reads the saved results. Every traversal is a separate command.
.DEFAULT_GOAL := check
PYTHON ?= python3
CFLAGS ?= -O3
CXXFLAGS ?= -O3
OPENMP ?= -fopenmp

.PHONY: check build lean lean-cache
check:
	$(PYTHON) searches/crosschecks/reports.py
	$(PYTHON) certificates/constants.py

lean-cache:
	bash lean/verify.sh cache

lean:
	bash lean/verify.sh

build: build/word_counts build/weighted_bounds build/bounded build/sparse \
       build/sparse_independent build/affine build/modular

build/%: certificates/%.cpp
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $(OPENMP) $< $(LDFLAGS) -o $@

build/%: searches/%.cpp
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $(OPENMP) $< $(LDFLAGS) -lgmpxx -lgmp -o $@

build/affine: searches/crosschecks/affine.cpp
	@mkdir -p $(@D)
	$(CXX) $(CPPFLAGS) $(CXXFLAGS) -std=c++17 $(OPENMP) $< $(LDFLAGS) -lgmpxx -lgmp -o $@

build/bounded: searches/bounded.c
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=gnu11 $(OPENMP) $< $(LDFLAGS) -lgmp -lm -o $@

build/modular: searches/crosschecks/modular.c
	@mkdir -p $(@D)
	$(CC) $(CPPFLAGS) $(CFLAGS) -std=gnu11 $(OPENMP) $< $(LDFLAGS) -lm -o $@
