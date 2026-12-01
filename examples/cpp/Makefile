CXX ?= g++
# __int128 (a GCC/Clang extension) is used for overflow-safe intermediates.
CXXFLAGS ?= -std=gnu++17 -O2 -Wall -Wextra

warren_truss: warren_truss.cpp
	$(CXX) $(CXXFLAGS) -o $@ $<

run: warren_truss
	./warren_truss 4

clean:
	rm -f warren_truss warren_cpp.json warren_cpp_tampered.json warren_cpp_stability.json warren_cpp_assembly.json lyapunov_cpp.json

.PHONY: run clean
