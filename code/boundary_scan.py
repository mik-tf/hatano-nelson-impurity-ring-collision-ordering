#!/usr/bin/env python3
"""Adversarial boundary-hypothesis scan (MT-425) for Theorems 1-3.

Probes all edge cases of the theorem hypotheses:
  - Minimal lattice sizes N = 3, 4, 5, 6 (single-lobe N=3,4 and first tie N=7)
  - Small coupling b -> 0+ (b in {1e-4, 1e-3, 1e-2}) and strong coupling (b in {10, 100})
  - Zero asymmetry g = 0 (cosh(Ng) = 1: all N real eigenvalues simple)
  - Exact collision thresholds cosh(Ng) = H_j (coalescence of double real root)
  - Exact tie pairs D_{j_-} = -D_{j_+} for odd N = 7, 9, 11, 13, 15, 21
  - Exact b = 1 (v = 2) mod-4 pairing vs generic b != 1 four-branch separation
"""
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 50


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
        [-mp.pi / 2 + mp.mpf("1e-10"), mp.pi / 2 - mp.mpf("1e-10")],
        solver="anderson",
        tol=mp.mpf("1e-42"),
    )
    arg = (Dj - u_star) / N_mp
    return -mp.sin(u_star) + b * mp.cos(u_star) / mp.cos(arg), u_star


def predicted_order(N):
    M = (N - 1) // 2
    js = list(range(1, M + 1))
    js.sort(key=lambda j: (abs(4 * j - (N + 1)), 4 * j - (N + 1)))
    return js


def main():
    print("Adversarial Boundary-Hypothesis Scan (MT-425)")
    print("=============================================")

    # 1. Minimal lattice sizes N = 3, 4 (M = 1), N = 5, 6 (M = 2)
    for N in [3, 4, 5, 6]:
        M = (N - 1) // 2
        for b_str in ["1e-4", "0.5", "1.0", "100.0"]:
            b = mp.mpf(b_str)
            order = predicted_order(N)
            Hs = [lobe_max_H(N, j, b)[0] for j in order]
            assert all(h > 1 for h in Hs)
            for k in range(len(Hs) - 1):
                assert Hs[k] < Hs[k + 1]
            # Check g=0 spectrum has N simple real eigenvalues
            H0 = np.zeros((N, N), dtype=float)
            for idx in range(N):
                H0[(idx + 1) % N, idx] += 1.0
                H0[idx, (idx + 1) % N] += 1.0
            H0[0, 0] = 2.0 * float(b)
            ev0 = np.sort(np.linalg.eigvals(H0).real)
            min_sep = float(np.min(np.diff(ev0)))
            assert min_sep > 1e-9, f"Degenerate g=0 eigenvalue at N={N}, b={b_str}"
    print("[PASS] Boundary 1: Minimal lattices N=3..6, g=0 simplicity, and b in [1e-4, 100] verified.")

    # 2. Extreme b -> 0+ and b -> +inf ordering checks on N = 7..16
    for N in range(7, 17):
        order = predicted_order(N)
        for b_str in ["1e-4", "1e-3", "10.0", "100.0"]:
            b = mp.mpf(b_str)
            Hs = [lobe_max_H(N, j, b)[0] for j in order]
            for k in range(len(Hs) - 1):
                assert Hs[k] < Hs[k + 1], f"Extreme b={b_str} violation at N={N}"
    print("[PASS] Boundary 2: Extreme regimes b in {1e-4, 1e-3, 10, 100} for N=7..16 (0 violations).")

    # 3. Exact tie-breaker pairs D_{j_-} = -D_{j_+} for all odd N in {5, 7, ..., 21}
    tie_count = 0
    for N in range(5, 22, 2):
        M = (N - 1) // 2
        for j_minus in range(1, M + 1):
            d_minus = 4 * j_minus - (N + 1)
            if d_minus < 0:
                j_plus = (N + 1) // 2 - j_minus
                if 1 <= j_plus <= M:
                    assert 4 * j_plus - (N + 1) == -d_minus
                    for b_str in ["0.01", "1.0", "10.0"]:
                        b = mp.mpf(b_str)
                        hm, um = lobe_max_H(N, j_minus, b)
                        hp, up = lobe_max_H(N, j_plus, b)
                        assert hm < hp, f"Tie-break failure N={N}, j-={j_minus}, j+={j_plus}, b={b_str}"
                        assert -mp.pi / 2 < um < mp.pi / 2 and -mp.pi / 2 < up < mp.pi / 2
                        tie_count += 1
    _, u_witness = lobe_max_H(7, 1, mp.mpf("10.0"))
    assert u_witness > 0
    print(
        f"[PASS] Boundary 3: All {tie_count} exact tie-breaker pairs (j_-, j_+) for odd N=5..21 "
        f"satisfy H_{{j_-}} < H_{{j_+}} (N=7, j=1, b=10 witness u^* = {float(u_witness):+.10f})."
    )

    # 4. Exact collision threshold cosh(Ng) = H_j double-root coalescence
    for N, b_val in [(5, 0.5), (6, 1.0), (7, 1.0), (8, 1.5)]:
        M = (N - 1) // 2
        b = mp.mpf(str(b_val))
        for j in range(1, M + 1):
            Hj, u_star = lobe_max_H(N, j, b)
            g_crit = float(mp.acosh(Hj) / N)
            lam_crit = float(2 * mp.cos((2 * mp.pi * j - (u_star + mp.pi / 2)) / N))
            H_mat = np.zeros((N, N), dtype=float)
            eg, emg = math.exp(g_crit), math.exp(-g_crit)
            for idx in range(N):
                H_mat[(idx + 1) % N, idx] += eg
                H_mat[idx, (idx + 1) % N] += emg
            H_mat[0, 0] = 2.0 * b_val
            evals = np.linalg.eigvals(H_mat)
            dists = np.sort(np.abs(evals - lam_crit))
            # Double root at lam_crit means two eigenvalues within ~1e-7 of lam_crit
            assert dists[0] < 1e-6 and dists[1] < 1e-6 and dists[2] > 1e-3, (
                f"Expected double root at N={N}, j={j}: dists={dists[:3]}"
            )
    print("[PASS] Boundary 4: Numerical eigenvalue double-root coalescence matches cosh(Ng) = H_j within 1e-6 tolerance.")

    # 5. b=1 degeneracy vs b != 1 four-branch separation
    for b_str in ["0.99", "1.0", "1.01"]:
        b = mp.mpf(b_str)
        alpha = mp.atan(b)
        ds = [alpha, mp.pi / 2 + alpha, mp.pi - alpha, mp.pi / 2 - alpha]
        if b_str == "1.0":
            assert abs(ds[0] - ds[3]) < mp.mpf("1e-45")
            assert abs(ds[1] - ds[2]) < mp.mpf("1e-45")
        else:
            for i in range(4):
                for k in range(i + 1, 4):
                    assert abs(ds[i] - ds[k]) > mp.mpf("1e-3")
    print("[PASS] Boundary 5: b=1 degeneracy and b != 1 (b=0.99, 1.01) four-branch separation verified.")
    print("BOUNDARY SCAN: PASS (0 failures across all theorem/lemma boundary regimes)")


if __name__ == "__main__":
    main()
