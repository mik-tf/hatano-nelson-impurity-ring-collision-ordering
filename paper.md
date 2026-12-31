---
title: "Strict Global Ordering of All Real-to-Complex Collisions and Sharp Inverse-Square Asymptotics in the Hatano-Nelson Impurity Ring"
author: "Michaël Perreault"
description: "We prove the strict global ordering of all real-to-complex eigenvalue collisions for every lattice size and positive impurity strength in the periodic Hatano-Nelson impurity ring, ruling out simultaneous complex-pair births and establishing an exact inverse-square finite-size law with mod-4 pairing at impurity strength two."
date: "2026-12-31"
format: "article"
toc: false
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header_title: "Hatano-Nelson impurity ring collision ordering"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    \usepackage{needspace}
    \numberwithin{lemma}{section}
    \makeatletter\AtBeginDocument{\let\c@corollary\c@theorem\let\thecorollary\thetheorem}\makeatother
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Consider the $N$-site periodic non-Hermitian Hatano-Nelson matrix $H_N(g, v)$ with nonreciprocal hoppings $e^g$ forward and $e^{-g}$ backward ($g \ge 0$) and a single real onsite impurity $v = 2b > 0$. Reducing the characteristic polynomial to $\det(\lambda I - H_N(g, 2b)) = 2 T_N(\lambda/2) - 2b U_{N-1}(\lambda/2) - 2\cosh(Ng)$ and combining Hermitian rank-one interlacing at $g = 0$ with Rolle's theorem, we prove that for every $g \ge 0$ away from the $M = \lfloor (N-1)/2 \rfloor$ positive lobe maxima $H_j(b, N) > 1$, the number of real eigenvalues equals $N - 2\#\{j : H_j(b, N) < \cosh(Ng)\}$, with exactly $1$ (odd $N$) or $2$ (even $N$) persistent real eigenvalues above all collisions. Using a symmetric lobe coordinate, we prove that for every $N \ge 3$ and every $v > 0$, the lobe maxima $H_j(b, N)$ are strictly increasing when $\{1, \dots, M\}$ is ordered by increasing $|D_j|$, where $D_j = 2\pi j - (N+1)\pi/2$, breaking exact ties $D_{j_-} = -D_{j_+}$ by placing $D_{j_-} < 0$ strictly before $D_{j_+} > 0$. Consequently, simultaneous complex-pair births never occur, and the first and last transitions always lie at $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$ and $j_{\mathrm{last}} = M$ (odd $N$) or $1$ (even $N$). Finally, we prove the sharp remainder law $N g_{\mathrm{first}}(2b, N) = \mathrm{arsinh}(b) + b d^2 / (2\sqrt{1+b^2}\,N^2) + O_b(N^{-4})$, where $d = \mathrm{dist}(N\pi/2 + \arctan b, 2\pi\mathbb{Z})$, explaining four distinct $N \bmod 4$ branches for $v \neq 2$ and the exact pairwise collapse of their leading $N^{-2}$ asymptotic coefficients into two branches $(0,3)$ and $(1,2) \bmod 4$ at $v = 2$. The ordering, extremal, and mod-$4$ theorems are proved in the Lean 4 library `lean/HatanoNelsonOrdering/` on Mathlib with zero `sorry` placeholders (matching the statement interface `lean/Challenge.lean`), and 28 concrete rational cases are certified by an exact integer/rational C99 Sturm checker.

**Keywords.** Hatano-Nelson model, non-Hermitian impurity, Chebyshev secular equation, real-to-complex transition, lobe ordering, finite-size asymptotics.

**MSC 2020.** 81Q12; 47B36; 15A18.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25840107](https://doi.org/10.5281/zenodo.25840107). Preprint. CC BY 4.0.*

# Introduction {#sec.intro}

Nonreciprocal tight-binding chains with asymmetric forward and backward hoppings were introduced by Hatano and Nelson [HN96, HN97] to model vortex pinning in type-II superconductors, where an imaginary vector potential drives a localization-delocalization transition accompanied by the migration of eigenvalues from the real axis into complex conjugate loops. For clean periodic rings of size $N$, Fourier diagonalization places every eigenvalue on an ellipse in the complex plane as soon as the asymmetry $g > 0$, whereas open boundaries collapse the spectrum onto the real interval $[-2, 2]$ through the non-Hermitian skin effect. Adding a single real onsite impurity $v > 0$ at site $0$ interpolates continuously between these two extremes: at $g = 0$ the matrix is Hermitian and has $N$ real eigenvalues, and as $g$ increases from $0$, real eigenvalues collide in pairs and split into complex conjugate pairs while a pinned bound state persists above the band.

Goldsheid and Khoruzhenko [GK98] analyzed eigenvalue distributions in random non-Hermitian Anderson rings, and recent exact-solution studies by Guo, Liu, Zhao, Liu, and Chen [GLZLC21] and Liu, Zeng, Li, and Chen [LZLC21] derived exact secular equations for generalized boundary conditions and single-impurity Hatano-Nelson rings. In particular, Eq. (12) and Appendix A of [LZLC21] express the single-impurity characteristic equation via $\lambda = 2\cos k$ in trigonometric form equivalent (away from $\sin k = 0$ and $\sin(Nk) = 0$) to $2T_N(\lambda/2) - v U_{N-1}(\lambda/2) = 2\cosh(Ng)$, identify its positive half-period intervals and their local extrema, and derive the leading large-$N$ crossover $v_c \sim 2\sinh(Ng)$, or equivalently $N g_{\mathrm{first}} \to \mathrm{arsinh}(v/2)$. Our polynomial identity (Lemma 2.1) extends this secular equation analytically across all $\lambda \in \mathbb{C}$.

A literature check conducted on 30 December 2026 across arXiv, Crossref, Zenodo, GitHub, Hexagon, and the static Lean Zulip archive through 25 October 2026 (live OpenAlex queries returned HTTP 429 rate-limit errors), together with full inspection of the proof bodies and intermediate estimates in [HN97, GLZLC21, LZLC21], found no proof ordering the complete sequence of finite-$N$ complex-pair collisions or deriving the $N^{-2}$ remainder law. Simply inverting the leading scale $\mathrm{arsinh}(v/2)$ leaves open whether multiple pairs can collide simultaneously, which lobe breaks reality first and last at finite $N$, and how finite-size corrections behave across residue classes of $N \bmod 4$.

The present work resolves all three questions unconditionally for every $N \ge 3$ and every positive impurity strength $v = 2b > 0$. Let $H_N(g, v)$ be the $N \times N$ real matrix with periodic entries
$$(H_N(g, v))_{m+1 \bmod N,\, m} = e^g, \qquad (H_N(g, v))_{m,\, m+1 \bmod N} = e^{-g} \qquad (0 \le m \le N - 1),$$
and single real onsite impurity $(H_N(g, v))_{0,0} = v = 2b > 0$, all other entries zero. Writing $T_N$ and $U_{N-1}$ for the Chebyshev polynomials of the first and second kind, we define the degree-$N$ secular polynomial
$$P_{N,v}(\lambda) := 2 T_N(\lambda/2) - v U_{N-1}(\lambda/2),$$
and, for $\lambda = 2\cos k$ with $k \in (0, \pi)$, the reduced secular function
$$f_{N,b}(k) := \frac{1}{2} P_{N,2b}(2\cos k) = \cos(Nk) - b \frac{\sin(Nk)}{\sin k}.$$
Set $M := \lfloor (N-1)/2 \rfloor$, and for each $j \in \{1, \dots, M\}$ define the $j$-th negative-sine lobe $I_j := ((2j-1)\pi/N, 2j\pi/N)$, parameterized by $k = (2\pi j - s)/N$ with $s \in [0, \pi]$, together with its lobe maximum
$$H_j(b, N) := \max_{0 \le s \le \pi} \left[\cos s + \frac{b \sin s}{\sin((2\pi j - s)/N)}\right].$$

```{=latex}
\begin{theorem}[Secular lobe reduction and real-eigenvalue counting law]\label{thm.secular}
For every integer $N \ge 3$, every $b = v/2 > 0$, and every $g \ge 0$:
\begin{enumerate}[label=(\arabic*)]
\item The characteristic polynomial satisfies $\det(\lambda I - H_N(g, 2b)) = P_{N,2b}(\lambda) - 2\cosh(Ng)$.
\item On each lobe $I_j$ ($1 \le j \le M$), $f_{N,b}$ attains a unique interior local maximum $H_j(b, N) > 1$, and $f_{N,b}(k) \le 1$ on $(0, \pi) \setminus \bigcup_{j=1}^M I_j$ except on $((N-1)\pi/N, \pi)$ when $N$ is even, where $P_{N,2b}$ is strictly decreasing on $(-\infty, r_1]$ with $r_1 \in (-2, 2\cos((N-1)\pi/N))$.
\item For every $g \ge 0$ with $\cosh(Ng) \notin \{H_1(b, N), \dots, H_M(b, N)\}$, all eigenvalues of $H_N(g, 2b)$ are simple and the number of real eigenvalues equals
$$N_{\mathrm{real}}(g) = N - 2\,\#\{j \in \{1, \dots, M\} : H_j(b, N) < \cosh(Ng)\}.$$
When $\cosh(Ng) = H_j(b, N)$, each matching lobe contributes one double real eigenvalue (counted with algebraic multiplicity $2$). Above $g_{\mathrm{last}} := \mathrm{arccosh}(\max_j H_j(b, N))/N$, exactly $N - 2M$ real eigenvalues persist for all $g$: one impurity bound state $\lambda_{\mathrm{imp}}(g) > 2$ when $N$ is odd, and both $\lambda_{\mathrm{imp}}(g) > 2$ and one lower-band-edge real eigenvalue $\lambda_{\mathrm{low}}(g) \le r_1 < 2\cos((N-1)\pi/N) = -2\cos(\pi/N)$ (which exits the band as $\lambda_{\mathrm{low}}(g) < -2$ once $\cosh(Ng) > 1 + bN$) when $N$ is even.
\end{enumerate}
\end{theorem}
```

<!-- statement
id: thm-secular
label: PROVED
certificate: [results/certify_c99.txt]
-->

Theorem 1 reduces the entire real-to-complex collision dynamics of $H_N(g, 2b)$ to the relative heights of the $M$ lobe maxima $H_1(b, N), \dots, H_M(b, N)$. Our second theorem establishes their complete strict global ordering.

```{=latex}
\begin{theorem}[Strict global ordering of all $M$ collisions]\label{thm.ordering}
For $N \ge 3$ and $j \in \{1, \dots, M\}$, define the center offset
$$D_j := 2\pi j - \frac{(N+1)\pi}{2} = \frac{\pi}{2}\bigl(4j - (N+1)\bigr).$$
Define the strict total order $\prec_N$ on $\{1, \dots, M\}$ by $j \prec_N l$ if and only if either $|D_j| < |D_l|$ or ($|D_j| = |D_l|$ and $D_j < 0 < D_l$). Then for every integer $N \ge 3$ and every $b > 0$:
$$j \prec_N l \implies H_j(b, N) < H_l(b, N).$$
In particular, all $M$ real-to-complex collision thresholds $g_{c,r} = \mathrm{arccosh}(H_{j_r})/N$ ($1 \le r \le M$) are strictly distinct, ruling out simultaneous complex-pair births for every $N \ge 3$ and every $v > 0$. The first and last transitions occur unconditionally at
$$j_{\mathrm{first}} = \left\lfloor \frac{N+2}{4} \right\rfloor, \qquad j_{\mathrm{last}} = \begin{cases} M = (N-1)/2 & \text{if } N \text{ is odd}, \\ 1 & \text{if } N \text{ is even}. \end{cases}$$
\end{theorem}
```

<!-- statement
id: thm-ordering
label: PROVED
certificate: [results/certify_c99.txt]
-->

By Theorem 2, the first real-to-complex collision always originates at $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$, whose center offset $D_{j_{\mathrm{first}}}$ cycles through $\{-\pi/2, -\pi, +\pi/2, 0\}$ according to $N \bmod 4$. Expanding around the asymptotic maximizer yields the sharp finite-size law and explains the exact symmetry collapse at $v = 2$.

```{=latex}
\begin{theorem}[Sharp $N^{-2}$ finite-size law and exact $v = 2$ mod-4 degeneracy]\label{thm.asymptotics}
Fix $b = v/2 > 0$ and put $\alpha := \arctan b \in (0, \pi/2)$ and $d(b, N) := \mathrm{dist}(N\pi/2 + \alpha, 2\pi\mathbb{Z})$. Then as $N \to \infty$, the first complex-pair birth threshold $g_{\mathrm{first}}(2b, N) = \mathrm{arccosh}(H_{j_{\mathrm{first}}}(b, N))/N$ satisfies
$$N\,g_{\mathrm{first}}(2b, N) = \mathrm{arsinh}(b) + \frac{b\,d(b, N)^2}{2\sqrt{1+b^2}\,N^2} + O_b(N^{-4}),$$
with explicit residue values
$$d(b, N) = \begin{cases} \alpha & N \equiv 0 \pmod 4, \\ \pi/2 + \alpha & N \equiv 1 \pmod 4, \\ \pi - \alpha & N \equiv 2 \pmod 4, \\ \pi/2 - \alpha & N \equiv 3 \pmod 4. \end{cases}$$
Consequently, for every $b \neq 1$ ($v \neq 2$), the four $N \bmod 4$ branches have pairwise strictly distinct $N^{-2}$ coefficients, whereas at $b = 1$ ($v = 2$, $\alpha = \pi/4$) their leading $N^{-2}$ asymptotic coefficients collapse into two paired values, $(0, 3) \bmod 4$ with $d = \pi/4$ and $(1, 2) \bmod 4$ with $d = 3\pi/4$.
\end{theorem}
```

<!-- statement
id: thm-asymptotics
label: PROVED
-->

Figure 1 illustrates Theorems 1 and 2 directly for $N = 9$ and $v = 1.4$ ($b = 0.7$), displaying both the four positive lobes $I_1, \dots, I_4$ of $f_{9, 0.7}(k)$ in their tie-broken collision order $(2, 3, 1, 4)$ and the resulting step-by-step drop of the direct matrix real-eigenvalue count from $9$ down to the single persistent impurity state.

![Secular lobe reduction and real-eigenvalue staircase for $N = 9$ and $v = 1.4$ ($b = 0.7$). Panel (a) plots the reduced secular function $f_{9, 0.7}(k)$ on $(0, \pi)$ together with its four positive lobes above $\cosh(Ng) = 1$, labeled by their Theorem 2 collision rank; the exact symmetry pair $(j_-, j_+) = (2, 3)$ with $D_2 = -\pi$ and $D_3 = +\pi$ satisfies $H_2 = 1.233 < H_3 = 1.267$. Panel (b) compares the direct numerical matrix eigenvalue count $N_{\mathrm{real}}(g)$ of $H_9(g, 1.4)$ (solid step curve) against the four predicted thresholds $g_{c,r} = \mathrm{arccosh}(H_{j_r})/9$ (dotted vertical lines), descending in steps of $2$ from $9$ to $1$.](figures/fig1_lobes_and_staircase.pdf)

<!-- audio-description
Figure 1 has two panels. Panel (a) plots the reduced secular function f_{9, 0.7}(k) over Bloch momentum k in (0, pi), oscillating across four positive arches above the dashed line cosh(Ng) = 1. Peak labels mark the four lobes in collision order: j = 2 (#1) with H_2 = 1.233, j = 3 (#2) with H_3 = 1.267, j = 1 (#3) with H_1 = 1.604, and j = 4 (#4) with H_4 = 1.886. Panel (b) shows the real eigenvalue count N_real(g) for 9x9 matrices vs non-Hermitian asymmetry g from 0 to 0.22: the step function starts at 9 and drops by 2 at each vertical dotted threshold g_{c,1}, g_{c,2}, g_{c,3}, g_{c,4}, settling at the single persistent real eigenvalue count of 1.
-->

The remainder of the paper is organized as follows. Section 2 proves Theorem 1 via the rank-one Chebyshev determinant identity, Hermitian interlacing at $g = 0$, and Rolle's theorem. Section 3 proves Theorem 2 by changing to the symmetric lobe coordinate $u = s - \pi/2$ and analyzing both unequal-$|D_j|$ pairs and exact $\pm d$ symmetry ties, along with the extremal index characterization. Section 4 proves Theorem 3 via a non-asymptotic quadratic completion-of-squares estimate and exact mod-$4$ distance analysis. Section 5 details the Lean 4 formalization, the zero-libm integer/rational C99 Sturm certifier, and the numerical verification suite.

# Secular reduction and real-eigenvalue counting {#sec.secular}

We establish Theorem 1 in three lemmas covering the characteristic polynomial, the $g = 0$ Hermitian interlacing spectrum, and the Rolle critical-point decomposition.

```{=latex}
\begin{lemma}[Chebyshev secular determinant]\label{lem.det}
For every $N \ge 3$, $b \in \mathbb{R}$, and $g \in \mathbb{R}$,
$$\det(\lambda I - H_N(g, 2b)) = 2 T_N(\lambda/2) - 2b\,U_{N-1}(\lambda/2) - 2\cosh(Ng).$$
In particular, for $\lambda = 2\cos k$ with $k \in (0, \pi)$, $\det(2\cos k\,I - H_N(g, 2b)) = 2\bigl(f_{N,b}(k) - \cosh(Ng)\bigr)$.
\end{lemma}
```

<!-- statement
id: lem-det
label: PROVED
-->

```{=latex}
\begin{proof}
Write $H_N(g, 2b) = H_N(g, 0) + 2b\,e_0 e_0^T$, where $e_0$ is the site-$0$ basis vector. Expanding $\det(\lambda I - H_N(g, 2b))$ by multilinearity in the first column yields
$$\det(\lambda I - H_N(g, 2b)) = \det(\lambda I - H_N(g, 0)) - 2b\,\det(\lambda I - J_{N-1}(g)),$$
where $J_{N-1}(g)$ is the $(N-1) \times (N-1)$ tridiagonal matrix obtained by deleting row $0$ and column $0$, having $0$ on the diagonal, $e^{-g}$ on the superdiagonal, and $e^g$ on the subdiagonal. The translation-invariant circulant $H_N(g, 0)$ has eigenvalues $\mu_m = e^g \omega^m + e^{-g} \omega^{-m}$ for $\omega = e^{2\pi i/N}$ and $m = 0, \dots, N-1$. Setting $\lambda = z + z^{-1}$ ($z \in \mathbb{C} \setminus \{0\}$) and $a_m := e^g \omega^m$, we factor each term as $\lambda - \mu_m = z^{-1}(z - a_m)(z - a_m^{-1})$. Multiplying over $m = 0, \dots, N - 1$ gives $\prod_{m=0}^{N-1} a_m = (-1)^{N-1} e^{Ng}$ and $\prod_{m=0}^{N-1}(z - a_m) = z^N - e^{Ng}$ while $\prod_{m=0}^{N-1}(z - a_m^{-1}) = z^N - e^{-Ng}$, whence
\begin{align*}
\prod_{m=0}^{N-1}(\lambda - \mu_m) &= z^{-N}(z^N - e^{Ng})(z^N - e^{-Ng}) \\
&= z^N + z^{-N} - (e^{Ng} + e^{-Ng}) = 2 T_N(\lambda/2) - 2\cosh(Ng).
\end{align*}
Since both sides are monic polynomials of degree $N$ in $\lambda$ agreeing on all $\lambda = z + z^{-1}$ with $z \neq 0$, the identity holds for all $\lambda \in \mathbb{C}$. Meanwhile, conjugating $J_{N-1}(g)$ by $D = \mathrm{diag}(1, e^g, \dots, e^{(N-2)g})$ removes $g$ completely: $D^{-1} J_{N-1}(g) D = J_{N-1}(0)$, whose characteristic polynomial satisfies the standard Chebyshev recurrence $\det(\lambda I - J_m(0)) = \lambda \det(\lambda I - J_{m-1}(0)) - \det(\lambda I - J_{m-2}(0))$ with base cases $1 = U_0(\lambda/2)$ and $\lambda = U_1(\lambda/2)$, so $\det(\lambda I - J_{N-1}(g)) = U_{N-1}(\lambda/2)$. Substituting $T_N(\cos k) = \cos(Nk)$ and $U_{N-1}(\cos k) = \sin(Nk)/\sin k$ gives the trigonometric form.
\end{proof}
```

Next we resolve the Hermitian spectrum at $g = 0$ completely.

```{=latex}
\begin{lemma}[Hermitian spectrum and strict interlacing at $g = 0$]\label{lem.g0}
For every $N \ge 3$ and every $b > 0$, the polynomial $P_{N,2b}(\lambda) - 2$ has $N$ simple real roots $r_1 < r_2 < \dots < r_N$ satisfying:
\begin{enumerate}[label=(\arabic*)]
\item $r_N > 2$;
\item for every $m \in \{1, \dots, M\}$, $2\cos(2\pi m/N)$ is a root and there is exactly one root strictly inside $\bigl(2\cos(2\pi m/N),\, 2\cos(2\pi(m-1)/N)\bigr)$;
\item when $N$ is even ($M = N/2 - 1$), $r_1$ lies strictly in $\bigl(-2,\, 2\cos(2\pi M/N)\bigr)$, whereas when $N$ is odd, $r_1 = 2\cos(2\pi M/N)$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-g0
label: PROVED
-->

```{=latex}
\begin{proof}
At $g = 0$, $H_N(0, 2b) = H_N(0, 0) + 2b\,e_0 e_0^T$ is real symmetric, and by Lemma~\ref{lem.det} its characteristic polynomial is $P_{N,2b}(\lambda) - 2$. The unperturbed circulant $H_N(0, 0)$ has orthonormal eigenbasis given by the symmetric cosine vector $c_0(j) = N^{-1/2}$ at eigenvalue $2$; for each $m \in \{1, \dots, M\}$, the two orthonormal vectors $c_m(j) = \sqrt{2/N}\cos(2\pi mj/N)$ and $s_m(j) = \sqrt{2/N}\sin(2\pi mj/N)$ at eigenvalue $\lambda_m^{(0)} := 2\cos(2\pi m/N)$; and, when $N$ is even, the staggered vector $c_{N/2}(j) = (-1)^j N^{-1/2}$ at eigenvalue $-2$.

Since $s_m(0) = 0$ for $1 \le m \le M$, each $s_m$ remains an eigenvector of $H_N(0, 2b)$ with eigenvalue $\lambda_m^{(0)}$. On the orthogonal complement $\mathcal{W} = \mathrm{span}\{c_m : 0 \le m \le \lfloor N/2 \rfloor\}$, every basis vector has nonzero overlap $w_m := |c_m(0)|^2 > 0$ with the impurity site $0$ ($w_0 = 1/N$, $w_m = 2/N$ for $1 \le m \le M$, and $w_{N/2} = 1/N$ for even $N$). Restricted to $\mathcal{W}$, the resolvent identity gives the secular equation
$$R(\lambda) := \frac{1}{2b} - \sum_{m=0}^{\lfloor N/2 \rfloor} \frac{w_m}{\lambda - \lambda_m^{(0)}} = 0.$$
Because every weight $w_m > 0$ and the poles $\lambda_m^{(0)}$ are strictly decreasing with $m$, we have $R'(\lambda) = \sum_m w_m (\lambda - \lambda_m^{(0)})^{-2} > 0$ on every open interval between consecutive poles and on $(2, \infty)$. Moreover, $R(\lambda) \to -\infty$ as $\lambda \to (\lambda_m^{(0)})^+$ and $R(\lambda) \to +\infty$ as $\lambda \to (\lambda_{m-1}^{(0)})^-$, while on $(2, \infty)$ the function $R(\lambda)$ increases strictly from $-\infty$ at $2^+$ to $1/(2b) > 0$ at $+\infty$. Hence $R$ has a unique simple zero strictly in $(2, \infty)$ and a unique simple zero strictly inside each open interval $(\lambda_m^{(0)}, \lambda_{m-1}^{(0)})$ for $1 \le m \le M$, plus one simple zero in $(-2, \lambda_M^{(0)})$ when $N$ is even (since $\lambda_{N/2}^{(0)} = -2$ is then present). Accounting for the $M$ fixed eigenvalues $\lambda_m^{(0)}$ on the odd subspace gives $1 + 2M + \mathbf{1}_{N\text{ even}} = N$ distinct real eigenvalues, so all $N$ roots of $P_{N,2b}(\lambda) - 2$ are simple.
\end{proof}
```

Combining Lemma 2.2 with Rolle's theorem locates every critical point and every positive lobe of $P_{N,2b}$.

```{=latex}
\begin{lemma}[Rolle critical-point classification and lobe uniqueness]\label{lem.rolle}
Under the assumptions of Lemma~\ref{lem.g0}:
\begin{enumerate}[label=(\arabic*)]
\item $P'_{N,2b}(\lambda)$ has $N - 1$ simple real roots $c_1 < \dots < c_{N-1}$ strictly interlacing $r_1 < \dots < r_N$, with $P_{N,2b}(c_i) > 2$ when $N - i$ is even and $P_{N,2b}(c_i) < 2$ when $N - i$ is odd.
\item The $M$ local maxima $P_{N,2b}(c_{N-2j})$ ($1 \le j \le M$) correspond via $\lambda = 2\cos k$ to unique interior maxima $2 H_j(b, N) > 2$ of $2 f_{N,b}(k)$ on $I_j = ((2j-1)\pi/N, 2j\pi/N)$.
\item On $[r_N, \infty)$, $P_{N,2b}$ increases strictly from $2$ to $+\infty$. On $(-\infty, r_1]$, $P_{N,2b}$ increases strictly from $-\infty$ to $2$ when $N$ is odd, and decreases strictly from $+\infty$ to $2$ when $N$ is even (with $r_1 \in (-2, 2\cos((N-1)\pi/N))$).
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-rolle
label: PROVED
certificate: [results/certify_c99.txt]
-->

```{=latex}
\begin{proof}
Since $P_{N,2b}(\lambda) - 2$ is a monic real polynomial of degree $N$ with $N$ simple real roots $r_1 < \dots < r_N$, Rolle's theorem yields a unique root $c_i \in (r_i, r_{i+1})$ of $P'_{N,2b}$ in each of the $N - 1$ open intervals, exhausting $\deg P'_{N,2b} = N - 1$ and forcing all $c_i$ to be simple. Because $P_{N,2b}(\lambda) \to +\infty$ as $\lambda \to +\infty$ and each $r_i$ is simple, $P_{N,2b}(\lambda) - 2$ is strictly positive on $(r_N, \infty)$ and alternates sign across $(r_i, r_{i+1})$: it is negative on $(r_{N-1}, r_N)$, positive on $(r_{N-2}, r_{N-1})$, and in general has sign $(-1)^{N-i}$ on $(r_i, r_{i+1})$. Since $c_i$ is the sole critical point in $(r_i, r_{i+1})$, it is a strict local maximum above $2$ when $N - i$ is even ($i = N - 2j$ for $1 \le j \le M$) and a strict local minimum below $2$ when $N - i$ is odd.

To identify the intervals $(r_{N-2j}, r_{N-2j+1})$ in momentum $k$, note from Lemma~\ref{lem.g0} that $r_{N-2j} = 2\cos(2j\pi/N)$ and $r_{N-2j+1} \in (2\cos(2j\pi/N), 2\cos(2(j-1)\pi/N)) \subset (-2, 2)$, so we may write $r_{N-2j+1} = 2\cos k^*_j$ with a unique momentum $k^*_j \in (2(j-1)\pi/N, 2j\pi/N) \subset (0, \pi)$. At the lobe midpoint boundary $k = (2j-1)\pi/N$, we have $\cos(Nk) = -1$ and $\sin(Nk) = 0$, so $f_{N,b}((2j-1)\pi/N) = -1 < 1$. Meanwhile, on the open-left subinterval $(2(j-1)\pi/N, (2j-1)\pi/N]$ (noting $2(j-1)\pi/N \ge 0$), we have $\sin k > 0$ and $\sin(Nk) \ge 0$, whence $f_{N,b}(k) \le \cos(Nk) \le 1$ (and for $j = 1$ at the $k \to 0^+$ endpoint, $P_{N,2b}(2) = 2 - 2bN < 2$). Thus $k^*_j$ cannot lie in $(2(j-1)\pi/N, (2j-1)\pi/N]$ and must satisfy $k^*_j \in ((2j-1)\pi/N, 2j\pi/N) = I_j$. Consequently, the strict local maximum $c_{N-2j} \in (r_{N-2j}, r_{N-2j+1})$ maps to a unique interior maximum of $f_{N,b}$ on $I_j$ equal to $H_j(b, N) > 1$.

Finally, $P'_{N,2b}$ has no roots in $(-\infty, r_1] \cup [r_N, \infty)$. Since $P_{N,2b}(\lambda) \sim \lambda^N$ as $\lambda \to \pm\infty$, $P_{N,2b}$ is strictly increasing on $[r_N, \infty)$ from $2$ to $+\infty$. When $N$ is odd, $P_{N,2b}(\lambda) \to -\infty$ as $\lambda \to -\infty$, so $P_{N,2b}$ increases strictly from $-\infty$ to $2$ on $(-\infty, r_1]$. When $N$ is even, $P_{N,2b}(-2) = 2 T_N(-1) - 2b\,U_{N-1}(-1) = 2 + 2bN > 2$ while $P_{N,2b}(2\cos((N-1)\pi/N)) = -2 < 2$, so $r_1 \in (-2, 2\cos((N-1)\pi/N))$ and $P_{N,2b}$ decreases strictly from $+\infty$ to $2$ on $(-\infty, r_1]$.
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.secular}]
Parts (1) and (2) follow immediately from Lemmas~\ref{lem.det}, \ref{lem.g0}, and~\ref{lem.rolle}. For part (3), fix $g \ge 0$ and put $L := 2\cosh(Ng) \ge 2$. Since $P'_{N,2b}$ vanishes only at $c_1, \dots, c_{N-1}$, the equation $P_{N,2b}(\lambda) = L$ can have a repeated root only when $L = P_{N,2b}(c_i)$ for some $i$; since $L \ge 2$ and every local minimum satisfies $P_{N,2b}(c_i) < 2$, repeated roots occur if and only if $\cosh(Ng) \in \{H_1(b, N), \dots, H_M(b, N)\}$.

Partition $\mathbb{R}$ at the roots $r_1 < \dots < r_N$ of $P_{N,2b} - 2$. At $g = 0$ ($L = 2$), Lemma~\ref{lem.g0} already gives $N_{\mathrm{real}}(0) = N$, matching the formula since $\cosh(0) = 1 < H_j(b, N)$ for all $j$. For $g > 0$ ($L > 2$), by Lemma~\ref{lem.rolle}(3), $[r_N, \infty)$ always contributes exactly $1$ simple root $\lambda_{\mathrm{imp}}(g) > r_N > 2$, while $(-\infty, r_1]$ contributes $0$ roots if $N$ is odd and exactly $1$ simple root $\lambda_{\mathrm{low}}(g) < r_1 < 2\cos((N-1)\pi/N) = -2\cos(\pi/N)$ if $N$ is even (reaching $\lambda_{\mathrm{low}}(g) < -2$ once $\cosh(Ng) > 1 + bN$). On every valley interval $(r_{N-2j-1}, r_{N-2j})$ ($P_{N,2b} < 2$), $P_{N,2b}(\lambda) = L \ge 2$ has $0$ roots. On each arch $(r_{N-2j}, r_{N-2j+1})$ ($1 \le j \le M$), $P_{N,2b}$ increases strictly from $2$ to $2H_j(b, N)$ on $[r_{N-2j}, c_{N-2j}]$ and decreases strictly from $2H_j(b, N)$ to $2$ on $[c_{N-2j}, r_{N-2j+1}]$. Hence each arch contributes $2$ simple real roots when $\cosh(Ng) < H_j(b, N)$, $1$ double root when $\cosh(Ng) = H_j(b, N)$ (algebraic multiplicity $2$ since $P'_{N,2b}(c_{N-2j}) = 0$ and $P''_{N,2b}(c_{N-2j}) \neq 0$), and $0$ real roots when $\cosh(Ng) > H_j(b, N)$. Summing across all intervals when $\cosh(Ng) \notin \{H_1(b, N), \dots, H_M(b, N)\}$ gives $N_{\mathrm{real}}(g) = (1 + \mathbf{1}_{N\text{ even}}) + 2\,\#\{j : H_j(b, N) > \cosh(Ng)\}$. Since $1 + \mathbf{1}_{N\text{ even}} + 2M = N$, this equals $N - 2\,\#\{j : H_j(b, N) < \cosh(Ng)\}$ away from critical thresholds, while at each threshold the matching arch contributes algebraic multiplicity $2$ to the real root count. Above $g_{\mathrm{last}}$, every arch has $0$ real roots, leaving $N - 2M$ real eigenvalues for all $g > g_{\mathrm{last}}$.
\end{proof}
```

# Strict global ordering of all collisions {#sec.ordering}

We now prove Theorem 2 by recasting the lobe maximization in a centered variable $u = s - \pi/2 \in [-\pi/2, \pi/2]$. Recall $D_j = 2\pi j - (N+1)\pi/2 = \frac{\pi}{2}(4j - (N+1))$.

```{=latex}
\begin{lemma}[Symmetric lobe coordinate and interior attainment]\label{lem.sym}
For every $N \ge 3$, $b > 0$, $j \in \{1, \dots, M\}$, and $u \in [-\pi/2, \pi/2]$ (corresponding to $s = u + \pi/2 \in [0, \pi]$):
\begin{enumerate}[label=(\arabic*)]
\item $\sin\bigl((2\pi j - (u + \pi/2))/N\bigr) = \cos\bigl((D_j - u)/N\bigr)$, so $H_j(b, N) = \max_{u \in [-\pi/2, \pi/2]} g_j(u)$ where
$$g_j(u) := -\sin u + \frac{b\cos u}{\cos\bigl((D_j - u)/N\bigr)}.$$
\item $|(D_j - u)/N| \le \pi/2 - \pi/N < \pi/2$ and $\cos((D_j - u)/N) > 0$ on all of $[-\pi/2, \pi/2]$.
\item Every maximizer $u^*_j$ of $g_j$ on $[-\pi/2, \pi/2]$ lies strictly in the interior $(-\pi/2, \pi/2)$.
\end{enumerate}
\end{lemma}
```

<!-- statement
id: lem-sym
label: PROVED
-->

```{=latex}
\begin{proof}
Expanding $D_j = 2\pi j - (N+1)\pi/2$ gives
$$\frac{2\pi j - (u + \pi/2)}{N} = \frac{N\pi/2 + D_j - u}{N} = \frac{\pi}{2} + \frac{D_j - u}{N},$$
and $\sin(\pi/2 + \theta) = \cos\theta$, while $\cos(u + \pi/2) = -\sin u$ and $\sin(u + \pi/2) = \cos u$, proving (1). Since $1 \le j \le M \le (N-1)/2$ and $-\pi/2 \le u \le \pi/2$, we have
$$D_j - u \ge 2\pi - \frac{(N+1)\pi}{2} - \frac{\pi}{2} = -\frac{N\pi}{2} + \pi, \qquad D_j - u \le (N-1)\pi - \frac{(N+1)\pi}{2} + \frac{\pi}{2} = \frac{N\pi}{2} - \pi,$$
so $|(D_j - u)/N| \le \pi/2 - \pi/N < \pi/2$ and $\cos((D_j - u)/N) > 0$, proving (2). For (3), at the endpoints $g_j(\pi/2) = -1 < 1 = g_j(-\pi/2)$, so $u^*_j \neq \pi/2$. Moreover, for small $t \in (0, \min(\pi/4, b/\pi)]$, setting $u = -\pi/2 + t$ gives $g_j(-\pi/2 + t) = \cos t + b\sin t / \cos((D_j + \pi/2 - t)/N) \ge \cos t + b\sin t \ge 1 - t^2/2 + (2b/\pi)t > 1 = g_j(-\pi/2)$, so $u^*_j \neq -\pi/2$. Hence $u^*_j \in (-\pi/2, \pi/2)$.
\end{proof}
```

Next we handle pairs with unequal $|D_j| < |D_l|$ and exact symmetry ties $D_{j_-} = -D_{j_+} < 0$ separately.

```{=latex}
\begin{lemma}[Strict comparison for unequal $|D_j| < |D_l|$]\label{lem.unequal}
Let $N \ge 3$, $b > 0$, and $j, l \in \{1, \dots, M\}$ satisfy $|D_j| < |D_l|$. Then $|D_l| - |D_j| \ge \pi$, and for every interior point $u \in (-\pi/2, \pi/2)$,
$$|D_j - u| < |D_l - u| \qquad \text{and} \qquad g_j(u) < g_l(u).$$
Consequently, $H_j(b, N) < H_l(b, N)$.
\end{lemma}
```

<!-- statement
id: lem-unequal
label: PROVED
-->

```{=latex}
\begin{proof}
Write $D_j = (\pi/2) d_j$ and $D_l = (\pi/2) d_l$ with integers $d_j = 4j - (N+1)$ and $d_l = 4l - (N+1)$. Because $d_l - d_j = 4(l - j) \equiv 0 \pmod 4$, we have $d_l \equiv d_j \pmod 2$, so $|d_l|$ and $|d_j|$ have the same parity. Strict inequality $|d_j| < |d_l|$ therefore implies $|d_l| \ge |d_j| + 2$, i.e., $|D_l| - |D_j| \ge \pi$. For any $u \in (-\pi/2, \pi/2)$ we have $|u| < \pi/2$, so by the triangle inequality,
$$|D_j - u| \le |D_j| + |u| < |D_j| + \frac{\pi}{2} \le |D_l| - \frac{\pi}{2} < |D_l| - |u| \le |D_l - u|.$$
By Lemma~\ref{lem.sym}(2), both $(D_j - u)/N$ and $(D_l - u)/N$ belong to $(-\pi/2, \pi/2)$, where $\cos$ is even and strictly decreasing in the absolute value of its argument. Thus $0 < \cos((D_l - u)/N) < \cos((D_j - u)/N)$. Multiplying by $b\cos u > 0$ on $(-\pi/2, \pi/2)$ gives $g_j(u) < g_l(u)$. Taking $u = u^*_j \in (-\pi/2, \pi/2)$ from Lemma~\ref{lem.sym}(3) yields $H_j(b, N) = g_j(u^*_j) < g_l(u^*_j) \le H_l(b, N)$.
\end{proof}
```

```{=latex}
\begin{lemma}[Exact symmetry tie-breaker]\label{lem.tie}
Let $N \ge 3$, $b > 0$, and $1 \le j_- < j_+ \le M$ satisfy $D_{j_-} = -d < 0 < d = D_{j_+}$ (which occurs precisely when $N$ is odd and $j_- + j_+ = (N+1)/2$ with $j_- < j_+$). Then $H_{j_-}(b, N) < H_{j_+}(b, N)$.
\end{lemma}
```

<!-- statement
id: lem-tie
label: PROVED
-->

```{=latex}
\begin{proof}
Notice first that $d = D_{j_+} \ge \pi/2$ (in fact $d \ge \pi$ because $N$ is odd so $4j_+ - (N+1)$ is an even positive integer). By Lemma~\ref{lem.sym}(3), let $u^* \in (-\pi/2, \pi/2)$ attain $H_{j_-}(b, N) = g_{j_-}(u^*)$. We consider the three possible signs of $u^*$:

\emph{Case 1: $u^* < 0$.} Since $d > \pi/2 > -u^* > 0$, we have $|-d - u^*| = d + u^* < d - u^* = |d - u^*|$. As in Lemma~\ref{lem.unequal}, $0 < \cos((d - u^*)/N) < \cos((-d - u^*)/N)$, so $H_{j_-}(b, N) = g_{j_-}(u^*) < g_{j_+}(u^*) \le H_{j_+}(b, N)$.

\emph{Case 2: $u^* = 0$.} Here $H_{j_-}(b, N) = g_{j_-}(0) = g_{j_+}(0) = b / C$, where $C := \cos(d/N) \in (0, 1)$. For any small $t \in (0, \min(\pi/4, 2C/(\pi b))]$, we have $|d/N| < |(d+t)/N| < \pi/2$ by Lemma~\ref{lem.sym}(2), so $\cos((d+t)/N) < C$. Using $\sin t \ge (2/\pi)t$ and $\cos t \ge 1 - t^2/2$,
\begin{align*}
g_{j_+}(-t) &= \sin t + \frac{b\cos t}{\cos((d+t)/N)} > \frac{2}{\pi}t + \frac{b(1 - t^2/2)}{C} \\
&= \frac{b}{C} + t\left(\frac{2}{\pi} - \frac{bt}{2C}\right) \ge \frac{b}{C} + \frac{t}{\pi} > g_{j_+}(0).
\end{align*}
Hence $H_{j_-}(b, N) = g_{j_+}(0) < g_{j_+}(-t) \le H_{j_+}(b, N)$.

\emph{Case 3: $u^* > 0$.} Reflecting to $-u^* \in (-\pi/2, 0)$ leaves the denominator unchanged because $\cos((-d - u^*)/N) = \cos((d + u^*)/N) = \cos((d - (-u^*))/N)$, while $-\sin u^* < 0 < \sin u^* = -\sin(-u^*)$. Thus
$$H_{j_-}(b, N) = g_{j_-}(u^*) < g_{j_+}(-u^*) \le H_{j_+}(b, N).$$
In all three cases, $H_{j_-}(b, N) < H_{j_+}(b, N)$.
\end{proof}
```

Remarkably, Case 3 ($u^* > 0$) in Lemma 3.3 is not vacuous: for $N = 7$ and $b = 10$, the maximizing coordinate of the negative-offset lobe $j_- = 1$ ($D_1 = -2\pi$) is $u^* \approx +0.124213 > 0$ (`results/boundary_scan.txt`), because $g'_{j_-}(0) = -1 + (b/N)\sec(2\pi/N)\tan(2\pi/N)$ turns positive at large $b$. Treating all three sign cases explicitly in Lemma 3.3 is therefore essential for an unconditional all-$b > 0$ proof.

```{=latex}
\begin{lemma}[Extremal collision indices]\label{lem.extremal}
For every $N \ge 3$, under the strict total order $\prec_N$ on $\{1, \dots, M\}$, the unique minimum element is $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$ and the unique maximum element is $j_{\mathrm{last}} = M$ if $N$ is odd and $j_{\mathrm{last}} = 1$ if $N$ is even.
\end{lemma}
```

<!-- statement
id: lem-extremal
label: PROVED
-->

```{=latex}
\begin{proof}
Write $d(j) := 4j - (N+1)$ and $N = 4q + r$ with $q \ge 0$ and $r \in \{0, 1, 2, 3\}$. For $r = 0, 1, 2, 3$, direct substitution gives $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor = q, q, q+1, q+1$ and $d(j_{\mathrm{first}}) = -1, -2, +1, 0$, respectively. Note that $1 \le j_{\mathrm{first}} \le M$ holds for all $N \ge 3$ (checking $N = 3$: $j_{\mathrm{first}} = 1 = M$; $N = 4$: $j_{\mathrm{first}} = 1 = M$; for $N \ge 5$, $q \ge 1$ and $2j_{\mathrm{first}} \le N - 1$). Every $j \neq j_{\mathrm{first}}$ satisfies $|d(j) - d(j_{\mathrm{first}})| \ge 4$. When $r \in \{0, 2, 3\}$, we have $|d(j_{\mathrm{first}})| \le 1 < 3 \le |d(j)|$; when $r = 1$ ($d(j_{\mathrm{first}}) = -2$), either $|d(j)| \ge 6 > 2$ or $j = q + 1$ with $d(q+1) = +2 > 0 > -2 = d(j_{\mathrm{first}})$ (and $2(q+1) = 2q + 2 \le 4q = N - 1$ for $N \ge 5$). Thus $j_{\mathrm{first}} \prec_N j$ for every $j \in \{1, \dots, M\} \setminus \{j_{\mathrm{first}}\}$.

For $j_{\mathrm{last}}$, let $j \in \{1, \dots, M\}$. When $N$ is odd ($N = 2M + 1$), $d(j) = 4j - 2M - 2$ ranges symmetrically from $d(1) = -2M + 2$ to $d(M) = +2M - 2$. For every $j < M$, either $|d(j)| < 2M - 2 = |d(M)|$ or $j = 1$ with $d(1) = -(2M - 2) < 0 < d(M)$, so $j \prec_N M$. When $N$ is even ($N = 2M + 2$), $d(j) = 4j - 2M - 3$ ranges from $d(1) = -(2M - 1)$ to $d(M) = +2M - 3$, so $|d(1)| = 2M - 1 > |d(j)|$ for every $j \in \{2, \dots, M\}$, giving $j \prec_N 1$.
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.ordering}]
Combine Lemmas~\ref{lem.unequal}, \ref{lem.tie}, and~\ref{lem.extremal}. If $j \prec_N l$, then either $|D_j| < |D_l|$, in which case Lemma~\ref{lem.unequal} gives $H_j(b, N) < H_l(b, N)$, or $|D_j| = |D_l|$ with $D_j < 0 < D_l$, in which case $D_j = -D_l < 0$ and Lemma~\ref{lem.tie} gives $H_j(b, N) < H_l(b, N)$. Since $\mathrm{arccosh}$ is strictly increasing on $[1, \infty)$ and $H_j(b, N) > 1$ for all $j$, all $M$ thresholds $g_{c,r}$ are strictly increasing in the $\prec_N$-order. Lemma~\ref{lem.extremal} identifies $j_{\mathrm{first}}$ and $j_{\mathrm{last}}$.
\end{proof}
```

Table 1 records exact rational Sturm certifications (`code/certify_hatano_nelson.c`) across representative lattice sizes $N = 3, \dots, 11$ and rational impurity strengths $v \in \{1/2, 1, 2, 3\}$, confirming the exact $\prec_N$-ordering, strict disjoint separation of every adjacent pair of lobe maxima, and exact $j_{\mathrm{first}}$ and $j_{\mathrm{last}}$ values.

| $N$ | $v$ | $M$ | Certified collision order | $j_{\mathrm{first}}$ | $j_{\mathrm{last}}$ | $H_{\mathrm{first}}$ lower bound |
|:---:|:---:|:---:|:------------------|:---:|:---:|--------------:|
| 3 | $1$ | 1 | $[1]$ | 1 | 1 | $1.1341769111$ |
| 5 | $1/2$ | 2 | $[1, 2]$ | 1 | 2 | $1.0352474478$ |
| 6 | $2$ | 2 | $[2, 1]$ | 2 | 1 | $1.4724831347$ |
| 7 | $2$ | 3 | $[2, 1, 3]$ | 2 | 3 | $1.4187049049$ |
| 8 | $3$ | 3 | $[2, 3, 1]$ | 2 | 1 | $1.8124405364$ |
| 9 | $2$ | 4 | $[2, 3, 1, 4]$ | 2 | 4 | $1.4399457877$ |
| 10 | $1$ | 4 | $[3, 2, 4, 1]$ | 3 | 1 | $1.1263436037$ |
| 11 | $2$ | 5 | $[3, 2, 4, 1, 5]$ | 3 | 5 | $1.4160225594$ |

: Exact integer/rational Sturm certifications across representative $(N, v)$ cases (`results/certify_c99.txt`). The rightmost column lists the downward-truncated 10-digit value of the certified dyadic lower bound $P_{\mathrm{first},\mathrm{lo}} / (2 v_{\mathrm{den}} \cdot 2^{48N})$.

Figure 2 illustrates the symmetry tie-breaker mechanism of Lemma 3.3 for $N = 9$ and plots the normalized peak sequence $H_{j_r} / H_{j_{\mathrm{first}}}$ across multiple lattice sizes, highlighting the strict monotonicity across all $M$ collisions.

![Global collision ordering and exact symmetry tie-breaking. Panel (a) compares $g_2(u)$ ($D_2 = -\pi$) against $g_3(u)$ ($D_3 = +\pi$) for $N = 9, b = 0.7$; on the maximizing half $u < 0$, $g_2(u) < g_3(u)$ strictly, yielding $H_2 = 1.2331 < H_3 = 1.2669$. Panel (b) plots the normalized peak ratio $H_{j_r}/H_{j_{\mathrm{first}}}$ against the Theorem 2 rank $r \in \{1, \dots, M\}$ for $N \in \{8, 9, 12, 15, 20\}$ at $b = 0.5$, demonstrating strict monotonicity in every case.](figures/fig2_global_order_and_ties.pdf)

<!-- audio-description
Figure 2 has two panels. Panel (a) compares the shifted lobe curves g_2(u) (D_2 = -pi, green solid curve peaking at H_2 = 1.2331) and g_3(u) (D_3 = +pi, blue solid curve peaking at H_3 = 1.2669) over u in [-pi/2, pi/2], with the maximizing left half u < 0 shaded light blue where g_2(u) lies strictly below g_3(u). Panel (b) plots normalized peak ratios H_{j_r}/H_{j_first} vs Theorem 2 collision rank r = 1..9 for N = 8, 9, 12, 15, and 20 at b = 0.5; every curve rises strictly monotonically from 1.0.
-->

In particular, Theorem 2 identifies the unique winning lobe $j_{\mathrm{first}}$ at every $N \ge 3$, allowing an explicit finite-size asymptotic expansion of the leading transition threshold.

# Sharp finite-size asymptotics and mod-4 degeneracy {#sec.asymptotics}

We now prove Theorem 3 with an elementary non-asymptotic completion-of-squares argument that requires no implicit-function theorem. Fix $b > 0$ and set $\alpha := \arctan b \in (0, \pi/2)$, $u_0 := \alpha - \pi/2 \in (-\pi/2, 0)$, and
$$\phi_0(u) := -\sin u + b\cos u = \sqrt{1 + b^2}\cos(u - u_0).$$

```{=latex}
\begin{lemma}[Non-asymptotic $N^{-4}$ bound on $H_{j_{\mathrm{first}}}$]\label{lem.asympH}
For fixed $b > 0$, set $D_* := D_{j_{\mathrm{first}}}$ and $d_* := |D_* - u_0|$. Then for all sufficiently large $N$,
$$H_{j_{\mathrm{first}}}(b, N) = \sqrt{1+b^2} + \frac{b^2 d_*^2}{2\sqrt{1+b^2}\,N^2} + O_b(N^{-4}).$$
\end{lemma}
```

<!-- statement
id: lem-asympH
label: PROVED
-->

```{=latex}
\begin{proof}
Because $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$, Lemma~\ref{lem.extremal} gives $D_* \in \{-\pi, -\pi/2, 0, \pi/2\}$, so $|D_* - u| \le 3\pi/2$ for all $u \in [-\pi/2, \pi/2]$. Write $x_N(u) := (D_* - u)/N$. For $N \ge 6$, we have $|x_N(u)| \le \pi/4 < \pi/2$, where $\sec x = 1 + \frac{1}{2}x^2 + R(x)$ satisfies $|R(x)| \le C_0 x^4$ for an absolute constant $C_0 > 0$ (indeed $\sec x - 1 - x^2/2 = O(x^4)$ on $[-\pi/4, \pi/4]$). Substituting into $g_{j_{\mathrm{first}}}(u) = \phi_0(u) + b\cos u \, (\sec x_N(u) - 1)$ yields
$$g_{j_{\mathrm{first}}}(u) = \phi_0(u) + \frac{b\cos u}{2 N^2}(D_* - u)^2 + E_N(u), \qquad \sup_{u \in [-\pi/2, \pi/2]} |E_N(u)| \le \frac{C_1 b}{N^4},$$
for an absolute constant $C_1 > 0$.

For the lower bound, evaluate $g_{j_{\mathrm{first}}}$ at $u = u_0$. Since $\phi_0(u_0) = \sqrt{1+b^2}$ and $\cos u_0 = \sin\alpha = b/\sqrt{1+b^2}$, we obtain immediately
$$H_{j_{\mathrm{first}}}(b, N) \ge g_{j_{\mathrm{first}}}(u_0) \ge \sqrt{1+b^2} + \frac{b^2 d_*^2}{2\sqrt{1+b^2}\,N^2} - \frac{C_1 b}{N^4}.$$

For the matching upper bound, observe that $|u - u_0| \le \pi$ for all $u \in [-\pi/2, \pi/2]$, so using $1 - \cos\theta = 2\sin^2(\theta/2) \ge (2/\pi^2)\theta^2$ on $[-\pi, \pi]$, we have
$$\phi_0(u) = \sqrt{1+b^2}\cos(u - u_0) \le \sqrt{1+b^2} - c_0(u - u_0)^2, \qquad c_0 := \frac{2\sqrt{1+b^2}}{\pi^2} > 0.$$
Meanwhile, the function $\psi(u) := \frac{b}{2}\cos u \, (D_* - u)^2$ is smooth on $[-\pi/2, \pi/2]$ with $|\psi'(u)| \le C_2 b$ for an absolute constant $C_2 > 0$ (since $|D_* - u| \le 3\pi/2$), so $\psi(u) \le \psi(u_0) + C_2 b |u - u_0|$. Combining these bounds and completing the square gives, for every $u \in [-\pi/2, \pi/2]$,
\begin{align*}
g_{j_{\mathrm{first}}}(u) &\le \sqrt{1+b^2} + \frac{\psi(u_0)}{N^2} - c_0(u - u_0)^2 + \frac{C_2 b}{N^2}|u - u_0| + \frac{C_1 b}{N^4} \\
&\le \sqrt{1+b^2} + \frac{b^2 d_*^2}{2\sqrt{1+b^2}\,N^2} + \left(\frac{C_2^2 b^2}{4 c_0} + C_1 b\right) \frac{1}{N^4}.
\end{align*}
Taking the supremum over $u \in [-\pi/2, \pi/2]$ completes the proof.
\end{proof}
```

Next we identify $d_* = |D_{j_{\mathrm{first}}} - u_0|$ with $d(b, N) = \mathrm{dist}(N\pi/2 + \alpha, 2\pi\mathbb{Z})$ and prove the $v = 2$ degeneracy.

```{=latex}
\begin{lemma}[Exact $2\pi\mathbb{Z}$ distance and $b = 1$ mod-4 collapse]\label{lem.mod4}
For every $b > 0$ with $\alpha = \arctan b \in (0, \pi/2)$ and every $N \ge 3$:
$$|D_{j_{\mathrm{first}}} - u_0| = \mathrm{dist}\!\left(\frac{N\pi}{2} + \alpha,\, 2\pi\mathbb{Z}\right) = \begin{cases} \alpha & N \equiv 0 \pmod 4, \\ \pi/2 + \alpha & N \equiv 1 \pmod 4, \\ \pi - \alpha & N \equiv 2 \pmod 4, \\ \pi/2 - \alpha & N \equiv 3 \pmod 4. \end{cases}$$
Consequently, the four residue values are pairwise strictly distinct for every $b \neq 1$, whereas at $b = 1$ ($\alpha = \pi/4$) they collapse to $\{\pi/4, 3\pi/4\}$, pairing $(0, 3) \bmod 4$ and $(1, 2) \bmod 4$.
\end{lemma}
```

<!-- statement
id: lem-mod4
label: PROVED
-->

```{=latex}
\begin{proof}
Write $N = 4q + r$ with $q \ge 0$ and $r \in \{0, 1, 2, 3\}$. From Lemma~\ref{lem.extremal}, $D_{j_{\mathrm{first}}} = -\pi/2, -\pi, +\pi/2, 0$ for $r = 0, 1, 2, 3$, respectively. Since $u_0 = \alpha - \pi/2$, substituting gives
$$D_{j_{\mathrm{first}}} - u_0 = \begin{cases} -\alpha & r = 0, \\ -\pi/2 - \alpha & r = 1, \\ \pi - \alpha & r = 2, \\ \pi/2 - \alpha & r = 3, \end{cases}$$
whose absolute values are $\alpha, \pi/2 + \alpha, \pi - \alpha, \pi/2 - \alpha$. On the other hand, writing $N\pi/2 + \alpha = 2\pi q + r\pi/2 + \alpha$, for $r \in \{0, 1\}$ the offset $r\pi/2 + \alpha$ lies in $(0, \pi)$ so the nearest integer multiple of $2\pi$ is $2\pi q$ (giving distance $r\pi/2 + \alpha$), whereas for $r \in \{2, 3\}$ the offset $r\pi/2 + \alpha$ lies in $(\pi, 2\pi)$ so the nearest integer multiple of $2\pi$ is $2\pi(q+1)$ (giving distance $2\pi - (r\pi/2 + \alpha)$). These match $|D_{j_{\mathrm{first}}} - u_0|$ identically. Since $\alpha \in (0, \pi/2)$, we have $\alpha, \pi/2 - \alpha \in (0, \pi/2)$ and $\pi/2 + \alpha, \pi - \alpha \in (\pi/2, \pi)$, so the only possible equalities among the four values are $\alpha = \pi/2 - \alpha$ and $\pi/2 + \alpha = \pi - \alpha$, both equivalent to $\alpha = \pi/4$, i.e., $b = 1$.
\end{proof}
```

```{=latex}
\begin{proof}[Proof of Theorem~\ref{thm.asymptotics}]
Write $H_* := H_{j_{\mathrm{first}}}(b, N) = \sqrt{1 + b^2} + h_N$, where $h_N = b^2 d(b, N)^2 / (2\sqrt{1+b^2}\,N^2) + O_b(N^{-4})$ by Lemmas~\ref{lem.asympH} and~\ref{lem.mod4}. Set $x_0 := \sqrt{1+b^2} > 1$ and $F(x) := \mathrm{arccosh}(x)$ on $(1, \infty)$. Then $F(x_0) = \mathrm{arsinh}(b)$, $F'(x_0) = (x_0^2 - 1)^{-1/2} = 1/b$, and $|F''(x)| = x(x^2 - 1)^{-3/2}$ is bounded on $[x_0 - \delta, x_0 + \delta]$ once $N$ is large enough that $|h_N| \le \delta := (x_0 - 1)/2$. By Taylor's theorem,
\begin{align*}
N\,g_{\mathrm{first}}(2b, N) &= \mathrm{arccosh}(x_0 + h_N) = \mathrm{arsinh}(b) + \frac{h_N}{b} + O_b(h_N^2) \\
&= \mathrm{arsinh}(b) + \frac{b\,d(b, N)^2}{2\sqrt{1+b^2}\,N^2} + O_b(N^{-4}).
\end{align*}
The residue formula and leading-$N^{-2}$ $b = 1$ pairing follow directly from Lemma~\ref{lem.mod4}.
\end{proof}
```

Table 2 compares Theorem 3 against 50-digit `mpmath` solutions at $N = 400, \dots, 403$ for $v = 1, 2, 3$, demonstrating agreement to 5-6 digits in the $N^2$-scaled coefficient and bounded $O(N^{-4})$ remainders, including the matching $c_2$ coefficients at $v = 2$.

| $v$ | $N$ | $N \bmod 4$ | Obs. $N^2(N g_{\mathrm{first}} - \mathrm{arsinh}\,b)$ | Pred. $c_2(b, N)$ | $N^4 \cdot \mathrm{Rem}$ |
|:--:|:--:|:------:|------------------:|----------------:|-----------:|
| $1.0$ | 400 | 0 | $0.048068693$ | $0.048068553$ | $+0.0223174$ |
| $1.0$ | 401 | 1 | $0.925514637$ | $0.925500067$ | $+2.3428574$ |
| $1.0$ | 402 | 2 | $1.603588925$ | $1.603571478$ | $+2.8196286$ |
| $1.0$ | 403 | 3 | $0.274092705$ | $0.274092357$ | $+0.0566256$ |
| $2.0$ | 400 | 0 | $0.218090968$ | $0.218089506$ | $+0.2339281$ |
| $2.0$ | 401 | 1 | $1.962845806$ | $1.962805556$ | $+6.4721983$ |
| $2.0$ | 402 | 2 | $1.962816987$ | $1.962805556$ | $+1.8472836$ |
| $2.0$ | 403 | 3 | $0.218089892$ | $0.218089506$ | $+0.0626389$ |
| $3.0$ | 400 | 0 | $0.401835295$ | $0.401831826$ | $+0.5550106$ |
| $3.0$ | 401 | 1 | $2.712884354$ | $2.712825992$ | $+9.3847376$ |
| $3.0$ | 402 | 2 | $1.938858902$ | $1.938848930$ | $+1.6115317$ |
| $3.0$ | 403 | 3 | $0.143839920$ | $0.143839472$ | $+0.0726596$ |

: High-precision (`mpmath`, 50 digits) verification of Theorem 3 at $N = 400, \dots, 403$ (`results/verify.txt`).

Figure 3 shows the four distinct $N \bmod 4$ branches at $v = 1$, the collapse of their leading $N^{-2}$ coefficients into two paired branches $(0, 3)$ and $(1, 2) \bmod 4$ at $v = 2$, and the $O(N^{-4})$ remainder decay across $N = 40, \dots, 403$.

![Finite-size remainder law and $v = 2$ mod-4 degeneracy. Panel (a) plots $N^2(N g_{\mathrm{first}} - \mathrm{arsinh}(v/2))$ for $N = 100, \dots, 143$, contrasting the four distinct branches at $v = 1$ (solid lines, circles) with the pairwise collapse of the leading $N^{-2}$ coefficients into two branches $(0, 3)$ and $(1, 2) \bmod 4$ at $v = 2$ (dashed lines, squares). Panel (b) confirms the $O(N^{-4})$ remainder scaling on a log-log plot for $v = 1$ across all four residue classes against a reference $N^{-4}$ slope.](figures/fig3_mod4_asymptotics.pdf)

<!-- audio-description
Figure 3 has two panels. Panel (a) plots N^2(N g_first - arsinh(v/2)) over N = 100..143, showing four cleanly separated horizontal branches for v = 1 (solid colored curves with circles) and two nearly overlapping paired branch families for v = 2 (dashed curves with squares near 0.218 for N = 0,3 mod 4 and near 1.963 for N = 1,2 mod 4). Panel (b) shows the absolute remainder |N g_first - arsinh(b) - c_2 N^-2| on log-log axes from N = 40 to 403 for v = 1 across all four mod-4 residue classes, decaying parallel to a dashed N^-4 reference line.
-->

With Theorems 1 through 3 established, Section 5 details the Lean 4 proofs, C99 Sturm certificates, and Python verification suite.

# Formal verification and exact certification {#sec.verification}

To reinforce Sections 2 to 4, we provide three independent verification layers in `lean/` and `code/`.

First, the Lean 4 library (`lean/HatanoNelsonOrdering/`, `v4.36.0` on Mathlib) formalizes the symmetric reduction (`lobe_cos_rewrite`, `lobe_denom_pos`), interior attainment (`exists_g_lobe_max`), unequal-offset ordering (`strict_secant_pair_order`), three-case tie-breaking (`strict_secant_tie_order`), global ordering (`strict_lobe_ordering`), extremality (`j_first_and_last_extremal`), and mod-$4$ collapse (`mod4_exact_dist`, `mod4_b1_degeneracy`), compiling with zero `sorry` placeholders, standard axioms only in `lean/AxiomsCheck.lean`, and `leanchecker` exit $0$ across all modules, matching the 88-line interface `lean/Challenge.lean`. Section 2 determinant/interlacing lemmas and Section 4 Taylor bounds are proved analytically and cross-checked symbolically and numerically in Python.

Second, the zero-libm C99 certifier (`code/certify_hatano_nelson.c`, 48-limb `BigInt` Sturm arithmetic, zero floating-point operations) certifies $N$ simple roots at $g = 0$, isolates critical points to width $2^{-40}$ ($[-128, 128]$ bisected to $2^{48}$), bounds the $M$ positive maxima via the mean value theorem, and checks the $\prec_N$ order across 28 rational pairs ($N = 3, \dots, 11$, $v \in \{1/2, 1, 2, 3\}$); `--selftest` passes $8/8$ controls and rejects $5/5$ mutants with `-O0 == -O2 == UBSan+ASan` parity under GCC 13.3 and zero FMA instructions (`code/cert_audit.txt`, `results/certify_c99.txt`).

Third, `code/verify.py` and `code/boundary_scan.py` verify the SymPy determinant ($N = 3, \dots, 10$), `numpy.linalg.eigvals` counts ($304$ probes), $152$ `(N, b)` pairs ($1,368$ pairs, $N = 3, \dots, 40$, 50-digit `mpmath`), Theorem 3 at $N \in \{200..203, 400..403, 800..803\}$, $b \in [10^{-4}, 100]$, all $75$ odd-$N$ ties ($N = 5, \dots, 21$), and numerical coalescence at $\cosh(Ng) = H_j$.

# Concluding remarks {#sec.concluding}

We have established the complete finite-$N$ real-to-complex collision structure of the periodic Hatano-Nelson lattice with a single real onsite impurity $v = 2b > 0$. By combining the exact Chebyshev secular identity with Hermitian rank-one interlacing at $g = 0$ and Rolle's theorem, all real-to-complex transitions reduce to the $M = \lfloor (N-1)/2 \rfloor$ positive lobe maxima $H_j(b, N)$ and the persistent real eigenvalues ($1$ for odd $N$, $2$ for even $N$). In the centered coordinate $u = s - \pi/2$, the triangle inequality on $|D_j - u|$ and a three-case reflection and finite-perturbation argument on exact $\pm d$ symmetry pairs prove that all $M$ collisions are strictly ordered by increasing $|D_j|$ with negative $D_j$ preceding positive $D_j$ on ties, excluding simultaneous complex-pair births for all $N \ge 3$ and $v > 0$. Expanding the winning lobe $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$ gives the sharp $N^{-2}$ law with $O_b(N^{-4})$ remainder and explains the exact pairwise mod-$4$ collapse of the leading $N^{-2}$ coefficients at $v = 2$.

Two scope boundaries apply to these results. First, all theorems assume a single positive real impurity $v > 0$ on a uniform periodic ring with real nonreciprocal hoppings $e^{\pm g}$ ($g \ge 0$). When $N$ is even, the staggered gauge $\psi_m \mapsto (-1)^m \psi_m$ gives $P_{N,-v}(-\lambda) = (-1)^N P_{N,v}(\lambda) = P_{N,v}(\lambda)$ so $v < 0$ reverses the spectrum symmetrically about $0$, whereas when $N$ is odd the factor $(-1)^N = -1$ negates the secular right-hand side $2\cosh(Ng)$ to $-2\cosh(Ng)$ and breaks the reflection symmetry; negative impurities, multiple impurities, complex impurity potentials, and generalized boundary link couplings lie outside the scope of this work. Second, Theorem 3 establishes the $O_b(N^{-4})$ remainder for each fixed $b > 0$ as $N \to \infty$ and makes no uniformity claim as $b \to 0^+$ or $b \to \infty$.

# Code and data {#sec.code}

Repository archive. The code and data are archived at https://github.com/mik-tf/hatano-nelson-impurity-ring-collision-ordering (DOI: 10.5281/zenodo.25840107).

The Lean 4 formalization (`lean/`), C99 certifier (`code/certify_hatano_nelson.c`), Python scripts (`code/verify.py`, `code/boundary_scan.py`, `code/make_figures.py`), and logs (`results/`) accompany this paper under strict non-FMA flags:
```bash
gcc -std=c99 -Wall -Wextra -Werror -pedantic -ffp-contract=off \
  -frounding-math -fno-fast-math -mno-fma -fno-builtin
```
Disassembly (`objdump -d`) verifies zero FMA instructions on both `-O0` and `-O2` binaries, and SHA-256 digests confirm byte-identical `-O0 == -O2 == UBSan+ASan` output under GCC 13.3 (`code/cert_audit.txt`). To reproduce all C99, Python, Lean 4, and checksum checks:
```bash
bash code/replay.sh
make lean
make verify-sums
```

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Naomichi Hatano and David R. Nelson, whose non-Hermitian localization formulation in *Vortex pinning and non-Hermitian quantum mechanics* [HN97], together with the Chebyshev secular reduction of Yanxia Liu, Yumeng Zeng, Linhu Li, and Shu Chen in *Exact solution of the single impurity problem in nonreciprocal lattices: Impurity-induced size-dependent non-Hermitian skin effect* [LZLC21], is the starting point of the global collision-ordering analysis here.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for exploratory computation, derivations, formalization, code, checks, figures, literature search and drafting.

# References {#sec.refs .unnumbered}

**[GK98]** I. Ya. Goldsheid and B. A. Khoruzhenko, *Distribution of Eigenvalues in Non-Hermitian Anderson Models*, Phys. Rev. Lett. **80** (1998), 2897-2900, doi:10.1103/PhysRevLett.80.2897, arXiv:cond-mat/9707230.

**[GLZLC21]** C.-X. Guo, C.-H. Liu, X.-M. Zhao, Y. Liu, and S. Chen, *Exact Solution of Non-Hermitian Systems with Generalized Boundary Conditions: Size-Dependent Boundary Effect and Fragility of the Skin Effect*, Phys. Rev. Lett. **127** (2021), 116801, doi:10.1103/PhysRevLett.127.116801, arXiv:2102.03781.

**[HN96]** N. Hatano and D. R. Nelson, *Localization Transitions in Non-Hermitian Quantum Mechanics*, Phys. Rev. Lett. **77** (1996), 570-573, doi:10.1103/PhysRevLett.77.570, arXiv:cond-mat/9603165.

**[HN97]** N. Hatano and D. R. Nelson, *Vortex pinning and non-Hermitian quantum mechanics*, Phys. Rev. B **56** (1997), 8651-8673, doi:10.1103/PhysRevB.56.8651, arXiv:cond-mat/9705290.

**[LZLC21]** Y. Liu, Y. Zeng, L. Li, and S. Chen, *Exact solution of the single impurity problem in nonreciprocal lattices: Impurity-induced size-dependent non-Hermitian skin effect*, Phys. Rev. B **104** (2021), 085401, doi:10.1103/PhysRevB.104.085401, arXiv:2106.03420.
