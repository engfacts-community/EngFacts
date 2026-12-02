FC = gfortran
# 128-bit integers (gfortran, flang, ifx) make the 64-bit rationals overflow-safe.
FFLAGS ?= -std=f2018 -O2 -Wall -Wextra

warren_truss: warren_truss.f90
	$(FC) $(FFLAGS) -o $@ $<

run: warren_truss
	./warren_truss 4

clean:
	rm -f warren_truss *.mod *.json

.PHONY: run clean
