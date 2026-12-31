---
title: "One Pair at a Time: How Real Spectra Break on a Nonreciprocal Ring"
author: "Michaël Perreault"
description: "A plain-English introduction to the strict global ordering of all real-to-complex eigenvalue collisions and the inverse-square finite-size law in the Hatano-Nelson impurity ring."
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
header_title: "How real spectra break on a nonreciprocal ring"
header-includes:
  - |
    ```{=latex}
    \usepackage{float}\floatplacement{figure}{H}
    ```
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** On a circular quantum ring where particles hop more easily clockwise than counterclockwise, all but one or two eigenvalues leave the real line immediately unless a local impurity pins the spectrum. As the hopping asymmetry increases, real eigenvalues collide in pairs and split into complex conjugates one pair after another, raising a basic question: can two pairs ever break simultaneously, and which modes survive longest? This companion essay explains the strict global collision-ordering theorem and the inverse-square finite-size law with mod-$4$ coefficient pairing proved in the research paper *Strict Global Ordering of All Real-to-Complex Collisions and Sharp Inverse-Square Asymptotics in the Hatano-Nelson Impurity Ring*.

**Keywords.** Hatano-Nelson model, non-Hermitian impurity, spectral transitions, finite-size asymptotics.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25840107](https://doi.org/10.5281/zenodo.25840107). Preprint. CC BY 4.0.*

# From Hermitian balance to nonreciprocal loops {#sec.intro}

In standard quantum mechanics, a symmetric hopping matrix has purely real eigenvalues. Hatano and Nelson [HN96, HN97] showed that biasing the hoppings on a periodic ring of $N$ sites ($e^g$ forward and $e^{-g}$ backward, $g > 0$) pulls $N - 1$ eigenvalues (for odd $N$, leaving one real mode at $2\cosh g$) or $N - 2$ eigenvalues (for even $N$, leaving two real modes at $\pm 2\cosh g$) off the real line onto a complex ellipse. Placing a single real potential barrier $v > 0$ at site $0$ competes against the nonreciprocal drift: at $g = 0$ all $N$ eigenvalues are real, and as $g$ grows, pairs of real eigenvalues coalesce and move off the real axis into complex conjugate pairs, while an impurity-pinned bound state remains real above the band.

Exact solutions for generalized boundary conditions were obtained by Guo, Liu, Zhao, Liu, and Chen [GLZLC21], and Liu, Zeng, Li, and Chen [LZLC21] reduced the single-impurity eigenvalue equation to a Chebyshev trigonometric identity and determined its asymptotic critical bias $N g_{\mathrm{first}} \to \mathrm{arsinh}(v/2)$. What remained open was the exact finite-$N$ sequence of all $M = \lfloor (N-1)/2 \rfloor$ collisions and the precise finite-size correction to the leading threshold.

# Why collisions never tie {#sec.order}

When the characteristic equation is written in the momentum variable $k$, the real-to-complex transitions correspond to $M$ positive arches (lobes) above height $1$ of the function $\cos(Nk) - b\sin(Nk)/\sin k$, where $b = v/2$. Because $1/\sin k$ grows smallest near $k = \pi/2$ and largest near the band edges $k = 0$ and $k = \pi$, the middle lobes always have lower peaks than the edge lobes, so collisions start near the band center and march outward toward the band edges.

To resolve exact geometric ties in odd rings, where two lobes sit at equal distance from $k = \pi/2$, we shift to a centered lobe coordinate $u \in (-\pi/2, \pi/2)$. If the optimal coordinate $u^*$ of the negative-offset lobe is negative, that lobe already has a strictly smaller peak factor than its partner; if $u^* = 0$, a small shift on the positive-offset lobe beats the shared value; and if $u^* > 0$, reflecting $u^* \mapsto -u^*$ to the partner lobe preserves the denominator while strictly increasing the $-\sin u$ numerator. In all three cases, the negative-offset lobe breaks strictly earlier for every $N \ge 3$ and every $v > 0$. Simultaneous complex-pair births are therefore impossible: eigenvalues always leave the real axis one pair at a time, starting at $j_{\mathrm{first}} = \lfloor (N+2)/4 \rfloor$ and finishing at $j_{\mathrm{last}} = M$ (odd $N$) or $1$ (even $N$), leaving $1$ (odd $N$) or $2$ (even $N$) permanent real states.

![Complex-pair transitions and mod-4 finite-size branches in the Hatano-Nelson impurity ring. Panel (a) tracks the eigenvalues of $H_9(g, 1.4)$ in the complex plane as $g$ increases from $0$ (all 9 real) through $g = 0.11$ (2 complex pairs) to $g = 0.22$ (4 complex pairs plus 1 persistent real bound state). Panel (b) plots the scaled finite-size shift $N^2(N g_{\mathrm{first}} - \mathrm{arsinh}(v/2))$ across $N = 80, \dots, 123$, showing four distinct $N \bmod 4$ branches at $v = 1$ whose leading $N^{-2}$ asymptotic coefficients collapse into two paired values at $v = 2$.](figures/fig1_hn_transitions.pdf)

<!-- audio-description
Intro Figure 1 has two panels. Panel (a) plots eigenvalues of H_9(g, 1.4) in the complex plane: at g = 0 all 9 black crosses lie on the real line; at g = 0.11 two complex-conjugate pairs (4 blue circles) detach onto a central loop while 5 remain real; at g = 0.22 four complex-conjugate pairs (8 orange squares) form a loop while a single bound state persists above +2 on the real axis. Panel (b) plots N^2(N g_first - arsinh(v/2)) for N = 80..123, contrasting four distinct v = 1 branches against two paired v = 2 branches.
-->

These geometric comparisons determine the complete collision sequence at every lattice size and lead directly to an exact inverse-square scaling law for the scaled threshold $N g_{\mathrm{first}}$.

# The inverse-square law and the mod-4 collapse {#sec.mod4}

As Figure 1 shows, zooming into the first transition threshold reveals a sharp $N^{-2}$ finite-size correction governed by the distance $d = \mathrm{dist}(N\pi/2 + \arctan b, 2\pi\mathbb{Z})$, with an $O_b(N^{-4})$ remainder. Because $N$ cycles modulo $4$ in $N\pi/2 \bmod 2\pi$, a generic impurity strength $v \neq 2$ splits into four distinct asymptotic branches. At $v = 2$ ($b = 1$, $\arctan b = \pi/4$), the distances for $N \equiv 0, 3 \pmod 4$ both equal $\pi/4$, and those for $N \equiv 1, 2 \pmod 4$ both equal $3\pi/4$, collapsing the four leading $N^{-2}$ asymptotic coefficients into two exact pairs.

# Scope and verification {#sec.scope}

The results cover every periodic ring of size $N \ge 3$ and every positive real impurity strength $v > 0$; negative impurities (for which the sign-reversal symmetry fails on odd rings), multi-impurity potentials, complex potentials, and generalized boundary couplings lie outside the scope of this work. The strict ordering, extremal index, and mod-$4$ distance theorems are formalized with zero `sorry` placeholders in the Lean 4 proof modules (`lean/HatanoNelsonOrdering/`, matching the statement interface `lean/Challenge.lean`), and an exact integer/rational C99 Sturm certifier verifies the full collision sequence on 28 concrete rational cases with zero floating-point arithmetic.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Naomichi Hatano and David R. Nelson, whose non-Hermitian localization formulation in *Vortex pinning and non-Hermitian quantum mechanics* [HN97], together with the Chebyshev secular reduction of Yanxia Liu, Yumeng Zeng, Linhu Li, and Shu Chen in *Exact solution of the single impurity problem in nonreciprocal lattices: Impurity-induced size-dependent non-Hermitian skin effect* [LZLC21], led us to the global collision-ordering problem on which the paper is built.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI), Gemini (Google), Grok (xAI) and Qwen (Alibaba) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

The full argument, including every theorem, Lean 4 formalization, C99 Sturm certification, and reproducibility command, is given in the accompanying research paper *Strict Global Ordering of All Real-to-Complex Collisions and Sharp Inverse-Square Asymptotics in the Hatano-Nelson Impurity Ring*.

# References {#sec.refs .unnumbered}

**[GLZLC21]** C.-X. Guo, C.-H. Liu, X.-M. Zhao, Y. Liu, and S. Chen, *Exact Solution of Non-Hermitian Systems with Generalized Boundary Conditions: Size-Dependent Boundary Effect and Fragility of the Skin Effect*, Phys. Rev. Lett. **127** (2021), 116801, doi:10.1103/PhysRevLett.127.116801, arXiv:2102.03781.

**[HN96]** N. Hatano and D. R. Nelson, *Localization Transitions in Non-Hermitian Quantum Mechanics*, Phys. Rev. Lett. **77** (1996), 570-573, doi:10.1103/PhysRevLett.77.570, arXiv:cond-mat/9603165.

**[HN97]** N. Hatano and D. R. Nelson, *Vortex pinning and non-Hermitian quantum mechanics*, Phys. Rev. B **56** (1997), 8651-8673, doi:10.1103/PhysRevB.56.8651, arXiv:cond-mat/9705290.

**[LZLC21]** Y. Liu, Y. Zeng, L. Li, and S. Chen, *Exact solution of the single impurity problem in nonreciprocal lattices: Impurity-induced size-dependent non-Hermitian skin effect*, Phys. Rev. B **104** (2021), 085401, doi:10.1103/PhysRevB.104.085401, arXiv:2106.03420.
