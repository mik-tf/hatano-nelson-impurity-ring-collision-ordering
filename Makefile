PYTHON ?= python3
MDTEXPDF ?= mdtexpdf

.PHONY: check figures pdf lean verify-sums

check:
	OMP_NUM_THREADS=1 $(PYTHON) code/run_all.py

figures:
	$(PYTHON) code/make_figures.py

pdf:
	$(MDTEXPDF) convert --read-metadata --lint=report paper.md hatano-nelson-impurity-ring-collision-ordering.pdf
	cd intro && $(MDTEXPDF) convert --read-metadata --lint=report intro.md intro.pdf

lean:
	cd lean && lake build && lake env lean AxiomsCheck.lean && for m in Defs LobeOrder ExtremalAndMod4; do lake env leanchecker HatanoNelsonOrdering.$$m || exit 1; done

verify-sums:
	cd results && sha256sum -c SHA256SUMS
