# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI), Qwen (Alibaba)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | `469bed822` | Initial manuscript, companion intro, Lean 4 formalization, zero-libm C99 Sturm certifier, Python verification, figures, and SHA256SUMS |
| 2026-12-30 | `75c302f25` | Applied Round 1 referee revisions (even-only odd-N negative-impurity reflection, Table 1 downward truncations and 2^{-40} width, intro three-case tie explanation, GCC 13.3 selftest parity, N=5..21 tie scan, and attribution precision); accepted independently by ChatGPT (OpenAI) and Qwen (Alibaba) (`Verdict: ACCEPT`, `CONVERGING: yes`) |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`ChatGPT (OpenAI)`, `Gemini (Google)`, `Grok (xAI)`, `Qwen (Alibaba)`), checked by independent cross-family referees (`MT-431`).

## Timeline

| Date | Step |
|:--|:--|
| 30 December 2026 | Constructed Chebyshev secular lobe reduction (`Theorem 1`), symmetric coordinate strict global ordering and three-case tie-breaker (`Theorem 2`), and sharp `N^{-2}` asymptotic law with exact `v = 2` mod-4 pairing (`Theorem 3`). |
| 30 December 2026 | Built standalone Lean 4 proof library (`lean/HatanoNelsonOrdering/`) on Mathlib `v4.36.0` (`0 sorry`, standard axioms only, `leanchecker` exit `0` across all 3 submodules, matching statement interface `lean/Challenge.lean`); built and ran zero-libm C99 Sturm certifier (`-O0 == -O2 == UBSan+ASan` under GCC 13.3, 0 FMA instructions, `8/8` controls, `5/5` mutants rejected) and pure-Python `mpmath`/SymPy/NumPy verification (`N in {200..203, 400..403, 800..803}` asymptotics) and boundary scan (all 75 odd `N = 5..21` ties). |
| 30 December 2026 | Completed independent cross-family priority audit (`ChatGPT (OpenAI)`), Round 1/Round 2 mathematical and formal-verification refereeing (`ChatGPT (OpenAI)` and `Qwen (Alibaba)`), and MT-45 writing/figure craft review (`Qwen (Alibaba)`). |

## Not done

- No human referee has examined the proof.
- The Lean 4 formalization certifies the trigonometric lobe transformation, strict global ordering (`strict_lobe_ordering`), extremal indices (`j_first_and_last_extremal`), and `2*pi*Z` mod-4 distance and `b = 1` degeneracy (`mod4_exact_dist`, `mod4_b1_degeneracy`). The matrix determinant and Hermitian resolvent interlacing lemmas (`Section 2`) and Taylor completion-of-squares asymptotics (`Section 4`) are proved analytically in `paper.md` and cross-checked symbolically, via integer/rational Sturm sequences in C99, and at 50-digit `mpmath` precision.

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 2.1 (`lem.det`: Chebyshev secular determinant) | cited + new extension (`[LZLC21]` Eq. (12) trigonometric secular equation extended globally to `P_{N,v}(\lambda) = 2\cosh(Ng)` on all `\mathbb{C}`) | matrix determinant multilinearity and Chebyshev recurrence; verified symbolically via SymPy for `N = 3..10` (`results/verify.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |
| Lemma 2.2 (`lem.g0`: Hermitian spectrum and interlacing at `g = 0`) | new | rank-one resolvent interlacing on orthogonal Fourier subspace; certified by C99 Sturm root isolation for `N = 3..11` (`results/certify_c99.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |
| Lemma 2.3 (`lem.rolle`: Rolle critical-point decomposition) | new | Rolle critical-point alternation and lobe midpoint sign check; certified by C99 Sturm isolation (`results/certify_c99.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |
| Theorem 1 (`thm.secular`: Secular lobe reduction and real-eigenvalue count) | new | combines Lemmas 2.1-2.3; cross-checked against `numpy.linalg.eigvals` across 304 `(N, g, v)` probes (`results/verify.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |
| Lemma 4.1 (`lem.asympH`: Non-asymptotic `N^{-4}` bound on `H_{j_first}`) | new | `sec` Taylor remainder and quadratic completion of squares; verified at 50-digit `mpmath` precision for `N in {200..203, 400..403, 800..803}` (`results/verify.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |
| Theorem 3 (`thm.asymptotics`: Sharp `N^{-2}` law and `v = 2` degeneracy) | new | combines Lemma 4.1 with Lean-verified Lemma 4.2 via `arccosh` Taylor expansion; verified at `N = 400..403` (`results/verify.txt`) | ChatGPT (OpenAI), Qwen (Alibaba) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked): `[HN96]` doi:10.1103/PhysRevLett.77.570, `[HN97]` doi:10.1103/PhysRevB.56.8651, `[GK98]` doi:10.1103/PhysRevLett.80.2897, `[GLZLC21]` doi:10.1103/PhysRevLett.127.116801, `[LZLC21]` doi:10.1103/PhysRevB.104.085401.
- Scope note: Inspected full proof bodies and intermediate estimates of the cited literature, not merely title/abstract keyword searches.
- Verdict: CLEAR. `[LZLC21]` (Eq. 12 and Appendix A) derives the trigonometric secular equation away from `sin k = 0` and `sin(Nk) = 0`, analyzes the positive half-period intervals and minima, and derives the leading crossover `N g_{c,1} -> arsinh(v/2)`, while `[HN96, HN97, GK98, GLZLC21]` treat random disorder or generalized boundary couplings without an onsite impurity ordering theorem. None of the audited works prove the strict global ordering of all `M = floor((N-1)/2)` real-to-complex collision thresholds across all `N >= 3` and `v > 0`, the exact first and last collision indices, or the `N^{-2}` finite-size remainder law with exact `v = 2` mod-4 leading-coefficient pairing.
