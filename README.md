# Strict Global Ordering of All Real-to-Complex Collisions and Sharp Inverse-Square Asymptotics in the Hatano-Nelson Impurity Ring

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25840107](https://doi.org/10.5281/zenodo.25840107))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25840107.svg)](https://doi.org/10.5281/zenodo.25840107)

This research paper proves the strict global ordering of all real-to-complex eigenvalue collisions in the periodic non-Hermitian Hatano-Nelson ring with a single real onsite impurity for every lattice size `N >= 3` and every positive impurity strength `v = 2b > 0`, ruling out simultaneous complex-pair births and establishing an exact `N^{-2}` finite-size remainder law with `O_b(N^{-4})` error and pairwise mod-4 collapse at `v = 2`.

## Main results

- **Secular lobe reduction and real-eigenvalue counting (Theorem 1).** The characteristic polynomial satisfies `\det(\lambda I - H_N(g, 2b)) = 2 T_N(\lambda/2) - 2b U_{N-1}(\lambda/2) - 2\cosh(Ng)`. Hermitian rank-one interlacing at `g = 0` and Rolle's theorem decompose the spectrum into `M = \lfloor (N-1)/2 \rfloor` positive lobe maxima `H_j(b, N) > 1`, giving `N_{\mathrm{real}}(g) = N - 2\,\#\{j : H_j(b, N) < \cosh(Ng)\}` away from thresholds, with `1` (odd `N`) or `2` (even `N`) persistent real eigenvalues above `g_{\mathrm{last}}`.
- **Strict global ordering of all collisions (Theorem 2).** Ordering `j \in \{1, \dots, M\}` by increasing `|D_j|`, where `D_j = 2\pi j - (N+1)\pi/2`, and placing `D_{j_-} < 0` strictly before `D_{j_+} > 0` on ties, makes `H_j(b, N)` strictly increasing for every `N >= 3` and `b > 0`. Simultaneous complex-pair births never occur, and the first and last transitions lie at `j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor` and `j_{\mathrm{last}} = M` (odd `N`) or `1` (even `N`).
- **Sharp `N^{-2}` asymptotic law and `v = 2` mod-4 collapse (Theorem 3).** With `\alpha = \arctan b` and `d(b, N) = \mathrm{dist}(N\pi/2 + \alpha, 2\pi\mathbb{Z})`, `N g_{\mathrm{first}}(2b, N) = \mathrm{arsinh}(b) + b d(b, N)^2 / (2\sqrt{1+b^2}\,N^2) + O_b(N^{-4})`. Generic `v != 2` produces four distinct `N \bmod 4` branches, whereas at `v = 2` (`b = 1`) the leading `N^{-2}` coefficients for `(0, 3)` and `(1, 2) \bmod 4` match identically.

Negative impurities (`v < 0`), multiple impurities, complex potentials, and generalized boundary couplings lie outside the scope of this research paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `hatano-nelson-impurity-ring-collision-ordering.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 proof library (`0 sorry`) and `Challenge.lean` statement interface on Mathlib v4.36.0 |
| `code/` | zero-libm C99 Sturm certifier, Python verification, boundary scan, and figure scripts |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | archived check outputs, Lean build log, and file checksums |
| `PROVENANCE.md` | how the paper was made |

## Verification

```
pip install -r code/requirements.txt
make check      # zero-libm C99 Sturm certifier (-O0 == -O2 == UBSan, FMA=0) + Python checks
make figures    # redraws all figures
make pdf        # compiles the paper and intro PDFs
make lean       # needs elan; verifies Lean 4 proofs and leanchecker
```

The Lean 4 proof library (`lean/HatanoNelsonOrdering/`) builds cleanly (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`, `leanchecker` exit `0`, matching the statement interface `lean/Challenge.lean`) and verifies the trigonometric reduction, interior attainment, strict unequal-distance and tie-broken lobe ordering, extremal indices, and mod-4 distance degeneracy. The zero-libm C99 certifier (`code/certify_hatano_nelson.c`) verifies 28 concrete rational `(N, v)` cases with byte-identical `-O0 == -O2 == UBSan+ASan` outputs (GCC 13.3) and 5/5 mutant rejections.

## Cite as

Michaël Perreault, *Strict Global Ordering of All Real-to-Complex Collisions and Sharp Inverse-Square Asymptotics in the Hatano-Nelson Impurity Ring*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).
