#!/usr/bin/env python3
"""Generate publication figures for the Hatano-Nelson impurity ring collision-ordering paper
and its companion introduction (using pure NumPy/mpmath/matplotlib, zero SciPy).
"""
import math
from pathlib import Path
import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

mp.mp.dps = 35

ROOT = Path(__file__).resolve().parent.parent
FIG_DIR = ROOT / "figures"
INTRO_FIG_DIR = ROOT / "intro" / "figures"
FIG_DIR.mkdir(parents=True, exist_ok=True)
INTRO_FIG_DIR.mkdir(parents=True, exist_ok=True)

# Okabe-Ito colorblind-safe palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_TEAL = "#009E73"
C_PURPLE = "#CC79A7"
C_AMBER = "#E69F00"
C_SKY = "#56B4E9"
C_DARK = "#222222"


def lobe_max_H(N, j, b):
    N_mp = mp.mpf(N)
    Dj = 2 * mp.pi * j - (N_mp + 1) * mp.pi / 2

    def gp(u):
        arg = (Dj - u) / N_mp
        c = mp.cos(arg)
        s = mp.sin(arg)
        num = -mp.sin(u) * c - (mp.cos(u) * s) / N_mp
        return -mp.cos(u) + b * num / (c * c)

    u_star = mp.findroot(
        gp,
        [-mp.pi / 2 + mp.mpf("1e-8"), mp.pi / 2 - mp.mpf("1e-8")],
        solver="anderson",
        tol=mp.mpf("1e-28"),
    )
    arg = (Dj - u_star) / N_mp
    return float(-mp.sin(u_star) + b * mp.cos(u_star) / mp.cos(arg)), float(u_star)


def setup_style():
    plt.rcParams.update({
        "font.family": "serif",
        "font.size": 9.5,
        "axes.titlesize": 10.5,
        "axes.labelsize": 9.5,
        "legend.fontsize": 8.2,
        "xtick.labelsize": 8.5,
        "ytick.labelsize": 8.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "savefig.dpi": 300,
    })


def make_fig1_lobes_and_staircase():
    """Figure 1: (a) Secular curve f_{9, 0.7}(k) showing the 4 positive lobes in Theorem 2 order;
    (b) Real eigenvalue staircase N_real(g) vs exact thresholds H_j for N=9, v=1.4.
    """
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={"width_ratios": [1.25, 1.0]})

    N = 9
    b = 0.7
    ks = np.linspace(0.22, math.pi - 0.12, 1600)
    fs = np.cos(N * ks) - b * np.sin(N * ks) / np.sin(ks)

    ax1.axhline(1.0, color="#666666", lw=0.9, ls="--", label=r"$\cosh(Ng)=1$ ($g=0$)")
    ax1.plot(ks, fs, color=C_DARK, lw=1.4)

    order_colors = [C_TEAL, C_BLUE, C_AMBER, C_ORANGE]
    order = [2, 3, 1, 4]  # D_j = -pi, +pi, -3pi, +3pi
    Hs = {}
    for rank, j in enumerate(order):
        k_lo = (2 * j - 1) * math.pi / N
        k_hi = 2 * j * math.pi / N
        mask = (ks >= k_lo) & (ks <= k_hi)
        ax1.fill_between(ks[mask], 1.0, np.maximum(1.0, fs[mask]), color=order_colors[rank], alpha=0.16)
        h_val, u_star = lobe_max_H(N, j, mp.mpf(str(b)))
        k_star = (2 * j * math.pi - (u_star + math.pi / 2)) / N
        Hs[j] = h_val
        ax1.plot([k_star], [h_val], "o", color=order_colors[rank], ms=6.2, zorder=5)
        offsets = {
            1: (-0.30, 0.55),
            2: (-0.35, 0.58),
            3: (0.06, 0.55),
            4: (-0.52, 0.52),
        }
        dx, dy = offsets[j]
        ax1.annotate(
            f"$j={j}$ (#{rank+1})\n$H_{j}={h_val:.3f}$",
            xy=(k_star, h_val),
            xytext=(k_star + dx, h_val + dy),
            fontsize=7.8,
            color=order_colors[rank],
            fontweight="bold",
            arrowprops=dict(arrowstyle="->", color=order_colors[rank], lw=0.9),
        )

    ax1.set_xlim(0.2, math.pi - 0.1)
    ax1.set_ylim(-2.2, 4.35)
    ax1.set_xlabel(r"Bloch momentum $k \in (0, \pi)$")
    ax1.set_ylabel(r"$f_{9,\,0.7}(k) = \cos(9k) - 0.7\,\frac{\sin(9k)}{\sin k}$")
    ax1.set_title(r"(a) Positive lobes of $f_{9, 0.7}(k)$ and tie-broken maxima")
    ax1.legend(loc="lower right", frameon=True, framealpha=0.9)

    # Panel (b): staircase N_real(g) vs exact matrix eigenvalues
    gs_grid = np.linspace(0.0, 0.24, 180)
    n_reals = []
    for g_val in gs_grid:
        H_mat = np.zeros((N, N), dtype=float)
        eg, emg = math.exp(g_val), math.exp(-g_val)
        for idx in range(N):
            H_mat[(idx + 1) % N, idx] += eg
            H_mat[idx, (idx + 1) % N] += emg
        H_mat[0, 0] = 2.0 * b
        evals = np.linalg.eigvals(H_mat)
        n_reals.append(int(np.sum(np.abs(evals.imag) < 1e-7)))

    ax2.step(gs_grid, n_reals, where="post", color=C_BLUE, lw=2.0, label=r"Matrix $\mathrm{eig}(H_9)$ count")
    for rank, j in enumerate(order):
        g_c = math.acosh(Hs[j]) / N
        ax2.axvline(g_c, color=order_colors[rank], ls=":", lw=1.3)
        ax2.plot([g_c], [N - 2 * rank - 1], "o", color=order_colors[rank], ms=5.5, zorder=5)
        ax2.annotate(
            f"$g_{{c,{rank+1}}}$ ($j={j}$)",
            xy=(g_c, N - 2 * rank - 1),
            xytext=(g_c + 0.008, N - 2 * rank - 0.55),
            fontsize=7.8,
            color=order_colors[rank],
            arrowprops=dict(arrowstyle="->", color=order_colors[rank], lw=0.8),
        )
    ax2.set_xlim(0.0, 0.24)
    ax2.set_ylim(0.2, 9.7)
    ax2.set_yticks([1, 3, 5, 7, 9])
    ax2.set_xlabel(r"Non-Hermitian asymmetry $g$")
    ax2.set_ylabel(r"Real eigenvalue count $N_{\mathrm{real}}(g)$")
    ax2.set_title(r"(b) Real-eigenvalue staircase ($N=9, v=1.4$)")
    ax2.legend(loc="upper right", frameon=True, framealpha=0.9)

    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig1_lobes_and_staircase.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig2_global_order_and_ties():
    """Figure 2: (a) Asymmetric tie-breaker functions g_{j_-}(u) and g_{j_+}(u) for N=9, b=0.7;
    (b) Normalized thresholds H_j / H_{j_first} across N=7..20 showing strict monotonicity in rank.
    """
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))

    N = 9
    b = 0.7
    us = np.linspace(-math.pi / 2 + 1e-4, math.pi / 2 - 1e-4, 600)
    for j, col, lbl in [(2, C_TEAL, r"$j_-=2$ ($D_2=-\pi$)"), (3, C_BLUE, r"$j_+=3$ ($D_3=+\pi$)")]:
        Dj = 2 * math.pi * j - (N + 1) * math.pi / 2
        gs = -np.sin(us) + b * np.cos(us) / np.cos((Dj - us) / N)
        ax1.plot(us, gs, color=col, lw=1.7, label=lbl)
        h_val, u_star = lobe_max_H(N, j, mp.mpf(str(b)))
        ax1.plot([u_star], [h_val], "o", color=col, ms=6.0, zorder=5)
        ax1.annotate(
            f"$H_{j}={h_val:.4f}$",
            xy=(u_star, h_val),
            xytext=(u_star + (-0.42 if j == 2 else 0.25), h_val + (0.10 if j == 3 else -0.34)),
            fontsize=8.0,
            color=col,
            arrowprops=dict(arrowstyle="->", color=col, lw=0.8),
        )
    ax1.axvline(0.0, color="#888888", ls="--", lw=0.9)
    ax1.axvspan(-math.pi / 2, 0.0, color=C_SKY, alpha=0.08, label=r"Maximizing half $u < 0$")
    ax1.set_xlim(-math.pi / 2, math.pi / 2)
    ax1.set_ylim(-0.2, 1.50)
    ax1.set_xlabel(r"Symmetric lobe coordinate $u = s - \pi/2$")
    ax1.set_ylabel(r"Lobe objective $g_j(u)$")
    ax1.set_title(r"(a) Exact tie-breaker $g_2(u) < g_3(u)$ on $u<0$ ($N=9$)")
    ax1.legend(loc="lower left", frameon=True, framealpha=0.9)

    # Panel (b): strict ordering across N = 8, 9, 12, 15, 20 at b = 0.5
    b_p = mp.mpf("0.5")
    Ns_list = [(8, C_ORANGE, "o"), (9, C_TEAL, "s"), (12, C_BLUE, "^"), (15, C_PURPLE, "D"), (20, C_DARK, "v")]
    for N_val, col, mk in Ns_list:
        M = (N_val - 1) // 2
        js = list(range(1, M + 1))
        js.sort(key=lambda j: (abs(4 * j - (N_val + 1)), 4 * j - (N_val + 1)))
        Hs = [lobe_max_H(N_val, j, b_p)[0] for j in js]
        ratios = [h / Hs[0] for h in Hs]
        ranks = list(range(1, M + 1))
        ax2.plot(ranks, ratios, marker=mk, ms=4.8, lw=1.4, color=col, label=f"$N={N_val}$ ($M={M}$)")
    ax2.set_xlabel(r"Theorem 2 collision rank $r \in \{1, \dots, M\}$")
    ax2.set_ylabel(r"Normalized peak ratio $H_{j_r} / H_{j_{\mathrm{first}}}$")
    ax2.set_title(r"(b) Strict monotone peak sequence ($b = 0.5$)")
    ax2.legend(loc="upper left", frameon=True, framealpha=0.9)

    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig2_global_order_and_ties.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_fig3_mod4_asymptotics():
    """Figure 3: (a) N^2 (N g_first - asinh b) across N=100..160 showing 4 branches at v=1 vs
    exact 2-branch collapse at v=2; (b) Log-log O(N^{-4}) remainder decay for N=50..403.
    """
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1))

    res_colors = [C_BLUE, C_ORANGE, C_TEAL, C_PURPLE]
    Ns = list(range(100, 144))
    for v_val, ls, lbl_suf in [(1.0, "-", r"$v=1$ ($4$ branches)"), (2.0, "--", r"$v=2$ ($2$ paired branches)")]:
        b = mp.mpf(str(v_val)) / 2
        for r in range(4):
            xs = [n for n in Ns if n % 4 == r]
            ys = []
            for n in xs:
                j1 = (n + 2) // 4
                h1, _ = lobe_max_H(n, j1, b)
                ng = mp.acosh(mp.mpf(str(h1))) if False else mp.acosh(
                    # Recompute at full 35 digits
                    mp.mpf(str(h1))
                )
                # Compute high-precision directly for N^2 scaling:
                N_mp = mp.mpf(n)
                Dj = 2 * mp.pi * j1 - (N_mp + 1) * mp.pi / 2
                u_s = mp.findroot(
                    lambda u: -mp.cos(u) + b * (-mp.sin(u) * mp.cos((Dj - u) / N_mp) - mp.cos(u) * mp.sin((Dj - u) / N_mp) / N_mp) / (mp.cos((Dj - u) / N_mp) ** 2),
                    [-mp.pi / 2 + mp.mpf("1e-9"), mp.pi / 2 - mp.mpf("1e-9")],
                    solver="anderson",
                    tol=mp.mpf("1e-30"),
                )
                H_hp = -mp.sin(u_s) + b * mp.cos(u_s) / mp.cos((Dj - u_s) / N_mp)
                ng_hp = mp.acosh(H_hp)
                ys.append(float((ng_hp - mp.asinh(b)) * (n ** 2)))
            ax1.plot(xs, ys, ls=ls, marker="o" if v_val == 1.0 else "s", ms=3.5, lw=1.3,
                     color=res_colors[r], label=f"$N \\equiv {r}$ (mod 4), {lbl_suf}" if r < 2 or v_val == 1.0 else None)

    ax1.annotate(r"$v=2$: $(1,2)$ collapse", xy=(125, 1.96), xytext=(105, 1.72),
                 fontsize=8.0, color=C_DARK, arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8))
    ax1.annotate(r"$v=2$: $(0,3)$ collapse", xy=(124, 0.22), xytext=(104, 0.48),
                 fontsize=8.0, color=C_DARK, arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.8))
    ax1.set_ylim(-0.02, 2.15)
    ax1.set_xlabel(r"Ring size $N$")
    ax1.set_ylabel(r"$N^2 (N g_{\mathrm{first}} - \mathrm{arsinh}(v/2))$")
    ax1.set_title(r"(a) Mod-4 branches at $v=1$ and collapse at $v=2$")
    ax1.legend(loc="center", bbox_to_anchor=(0.50, 0.58), ncol=2, fontsize=6.4, frameon=True, framealpha=0.96)

    # Panel (b): log-log O(N^{-4}) remainder decay for v=1 (b=0.5)
    b = mp.mpf("0.5")
    alpha = mp.atan(b)
    bases = [40, 80, 160, 320, 400]
    for r in range(4):
        ns_r = [base + r for base in bases]
        rems = []
        for n in ns_r:
            j1 = (n + 2) // 4
            N_mp = mp.mpf(n)
            Dj = 2 * mp.pi * j1 - (N_mp + 1) * mp.pi / 2
            u_s = mp.findroot(
                lambda u: -mp.cos(u) + b * (-mp.sin(u) * mp.cos((Dj - u) / N_mp) - mp.cos(u) * mp.sin((Dj - u) / N_mp) / N_mp) / (mp.cos((Dj - u) / N_mp) ** 2),
                [-mp.pi / 2 + mp.mpf("1e-9"), mp.pi / 2 - mp.mpf("1e-9")],
                solver="anderson",
                tol=mp.mpf("1e-30"),
            )
            H_hp = -mp.sin(u_s) + b * mp.cos(u_s) / mp.cos((Dj - u_s) / N_mp)
            ng_hp = mp.acosh(H_hp)
            x = n * mp.pi / 2 + alpha
            d = abs(x - 2 * mp.pi * mp.nint(x / (2 * mp.pi)))
            c2 = b * d * d / (2 * mp.sqrt(1 + b * b))
            rems.append(float(abs(ng_hp - mp.asinh(b) - c2 / (n * n))))
        ax2.loglog(ns_r, rems, marker="o", ms=4.5, lw=1.4, color=res_colors[r], label=f"$N \\equiv {r}$ (mod 4)")

    ref_ns = np.array([40.0, 400.0])
    ax2.loglog(ref_ns, 2.0 * (ref_ns ** -4), "k--", lw=1.1, label=r"Reference slope $N^{-4}$")
    ax2.set_xlabel(r"Ring size $N$ (log scale)")
    ax2.set_ylabel(r"Remainder $|N g_{\mathrm{first}} - \mathrm{arsinh}(b) - c_2 N^{-2}|$")
    ax2.set_title(r"(b) Exact $O(N^{-4})$ remainder decay ($v = 1$)")
    ax2.legend(loc="lower left", frameon=True, framealpha=0.9)

    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(FIG_DIR / f"fig3_mod4_asymptotics.{ext}", bbox_inches="tight")
    plt.close(fig)


def make_intro_figure():
    """Companion introduction figure: clear visual of complex-pair births in the complex plane
    and the staircase / mod-4 branches for non-specialists.
    """
    setup_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.2, 4.0))

    N = 9
    v = 1.4
    gs_sample = [(0.0, C_BLUE, "o", r"$g=0$ (all 9 real)"),
                 (0.11, C_TEAL, "s", r"$g=0.11$ (2 complex pairs)"),
                 (0.22, C_ORANGE, "^", r"$g=0.22$ (4 pairs + 1 real)")]
    for g_val, col, mk, lbl in gs_sample:
        H_mat = np.zeros((N, N), dtype=float)
        eg, emg = math.exp(g_val), math.exp(-g_val)
        for idx in range(N):
            H_mat[(idx + 1) % N, idx] += eg
            H_mat[idx, (idx + 1) % N] += emg
        H_mat[0, 0] = v
        evals = np.linalg.eigvals(H_mat)
        ax1.scatter(evals.real, evals.imag, color=col, marker=mk, s=36, alpha=0.88, label=lbl, zorder=4)
    ax1.axhline(0.0, color="#888888", lw=0.8, ls="--")
    ax1.axvline(2.0, color="#AAAAAA", lw=0.8, ls=":")
    ax1.axvline(-2.0, color="#AAAAAA", lw=0.8, ls=":")
    ax1.set_xlim(-2.4, 3.0)
    ax1.set_ylim(-1.2, 1.2)
    ax1.set_xlabel(r"$\mathrm{Re}\,\lambda$")
    ax1.set_ylabel(r"$\mathrm{Im}\,\lambda$")
    ax1.set_title(r"(a) Spectrum of $H_9(g, 1.4)$ as $g$ increases")
    ax1.legend(loc="upper left", fontsize=7.6, frameon=True, framealpha=0.92)

    # Panel (b): mod-4 split at v=1 vs pairing at v=2
    res_colors = [C_BLUE, C_ORANGE, C_TEAL, C_PURPLE]
    Ns = list(range(80, 124))
    for v_val, ls, tag in [(1.0, "-", r"$v=1$"), (2.0, "--", r"$v=2$")]:
        b = mp.mpf(str(v_val)) / 2
        for r in range(4):
            xs = [n for n in Ns if n % 4 == r]
            ys = []
            for n in xs:
                j1 = (n + 2) // 4
                N_mp = mp.mpf(n)
                Dj = 2 * mp.pi * j1 - (N_mp + 1) * mp.pi / 2
                u_s = mp.findroot(
                    lambda u: -mp.cos(u) + b * (-mp.sin(u) * mp.cos((Dj - u) / N_mp) - mp.cos(u) * mp.sin((Dj - u) / N_mp) / N_mp) / (mp.cos((Dj - u) / N_mp) ** 2),
                    [-mp.pi / 2 + mp.mpf("1e-9"), mp.pi / 2 - mp.mpf("1e-9")],
                    solver="anderson",
                    tol=mp.mpf("1e-28"),
                )
                H_hp = -mp.sin(u_s) + b * mp.cos(u_s) / mp.cos((Dj - u_s) / N_mp)
                ng_hp = mp.acosh(H_hp)
                ys.append(float((ng_hp - mp.asinh(b)) * (n ** 2)))
            ax2.plot(xs, ys, ls=ls, marker="o" if v_val == 1.0 else "s", ms=3.5, lw=1.3, color=res_colors[r],
                     label=f"mod 4 = {r} ({tag})" if (v_val == 1.0 or r in (0, 1)) else None)
    ax2.set_ylim(-0.02, 2.15)
    ax2.set_xlabel(r"Ring size $N$")
    ax2.set_ylabel(r"$N^2(N g_{\mathrm{first}} - \mathrm{arsinh}(v/2))$")
    ax2.set_title(r"(b) Mod-4 oscillation and $v=2$ pairing")
    ax2.legend(loc="center", bbox_to_anchor=(0.50, 0.58), ncol=2, fontsize=6.4, frameon=True, framealpha=0.96)

    fig.tight_layout()
    for ext in ("pdf", "png"):
        fig.savefig(INTRO_FIG_DIR / f"fig1_hn_transitions.{ext}", bbox_inches="tight")
    plt.close(fig)


def main():
    make_fig1_lobes_and_staircase()
    make_fig2_global_order_and_ties()
    make_fig3_mod4_asymptotics()
    make_intro_figure()
    print("[PASS] Generated all main and companion intro figures cleanly.")


if __name__ == "__main__":
    main()
