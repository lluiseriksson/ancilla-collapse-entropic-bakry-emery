"""
Layer 4: Strictly Separated Floating-Point Exploratory & Convergence Diagnostics
(Not part of the formal proof certificate; reproduces numerical convergence tables
and phase-diagram coordinates in Figures 1(b), 2(a), and 2(b).)

Author: Lluis Eriksson
License: MIT
"""

import math
import numpy as np


def theta_log(a: float, b: float) -> float:
    if abs(a - b) < 1e-12 * max(a, b, 1.0):
        return 0.5 * (a + b)
    return (a - b) / math.log(a / b)


def d1_theta_log(a: float, b: float) -> float:
    if abs(a - b) < 1e-8 * max(a, b, 1.0):
        r = b / a - 1.0
        return 0.5 - r / 6.0 + r * r / 12.0 - r * r * r / 20.0
    L = math.log(a / b)
    return (L - (1.0 - b / a)) / (L * L)


def theta_wyd(a: float, b: float, alpha: float = 0.5) -> float:
    if abs(a - b) < 1e-12 * max(a, b, 1.0):
        return 0.5 * (a + b)
    return alpha * (1.0 - alpha) * (a - b) ** 2 / ((a**alpha - b**alpha) * (a ** (1.0 - alpha) - b ** (1.0 - alpha)))


def d1_theta_wyd(a: float, b: float, alpha: float = 0.5) -> float:
    h = 1e-7 * max(a, 1e-12)
    return (theta_wyd(a + h, b, alpha) - theta_wyd(a - h, b, alpha)) / (2.0 * h)


def run_nonabelian_m3_convergence():
    """Reproduce Figure 1(b): M_2 ancilla collapse convergence as eps -> 0+ for a random
    non-unitary GNS-symmetric Lindblad generator on M_3(C) under theta_log and theta_{WYD, 1/2}."""
    rng = np.random.default_rng(20261203)
    d = 3
    jumps = []
    for _ in range(3):
        A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        jumps.append(0.5 * (A + A.conj().T))

    def L_op(M):
        out = np.zeros_like(M, dtype=complex)
        for H in jumps:
            out += H @ M @ H - 0.5 * (H @ H @ M + M @ H @ H)
        return out

    def Gamma(X, Y):
        return 0.5 * (L_op(X.conj().T @ Y) - L_op(X).conj().T @ Y - X.conj().T @ L_op(Y))

    def Gamma2(X, Y):
        return 0.5 * (L_op(Gamma(X, Y)) - Gamma(X, L_op(Y)) - Gamma(L_op(X), Y))

    B = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    mu = B @ B.conj().T + 0.5 * np.eye(d)
    mu = mu / np.trace(mu).real * d
    C = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    psi = 0.5 * (C + C.conj().T)

    exact_G = (np.trace(mu @ Gamma(psi, psi)) / d).real
    exact_G2 = (np.trace(mu @ Gamma2(psi, psi)) / d).real
    exact_ratio = exact_G2 / exact_G
    print(f"=== Figure 1(b): Non-abelian M_3(C) non-unitary Lindblad exact ===")
    print(f"tau(mu Gamma)={exact_G:.6f}, tau(mu Gamma_2)={exact_G2:.6f}, ratio={exact_ratio:.6f}")

    evals, U = np.linalg.eigh(mu)
    Lmu_e = U.conj().T @ L_op(mu) @ U
    dpsi_list = [U.conj().T @ (H @ psi - psi @ H) @ U for H in jumps]
    dLpsi_list = [U.conj().T @ (H @ (-L_op(psi)) - (-L_op(psi)) @ H) @ U for H in jumps]

    print("  eps       | log err(A)   log err(B)   log ratio_err | WYD(1/2) err(A) WYD err(B)  WYD ratio_err")
    for exp_k in [1, 2, 3, 4, 6, 8, 10]:
        eps = 10.0 ** (-exp_k)
        row = []
        for th, d1th in [(theta_log, d1_theta_log), (theta_wyd, d1_theta_wyd)]:
            scale = 2.0 / (1.0 + eps)
            lam = scale * evals
            eps_s = scale * eps
            th_norm = th(1.0, eps)
            DD = np.zeros((d, d))
            for a in range(d):
                for b in range(d):
                    if abs(lam[a] - lam[b]) < 1e-12:
                        DD[a, b] = d1th(lam[a], eps_s)
                    else:
                        DD[a, b] = (th(lam[a], eps_s) - th(lam[b], eps_s)) / (lam[a] - lam[b])
            M_dd = DD * (scale * Lmu_e)
            vec_th = np.array([th(lam[a], eps_s) for a in range(d)])

            A_val = 0.0
            B_val = 0.0
            for dpsi, dLpsi in zip(dpsi_list, dLpsi_list):
                A_val += 0.5 / (2 * d) * (
                    np.sum(dpsi.conj() * (vec_th[:, None] * dpsi)).real
                    + np.sum(dpsi.conj() * (dpsi * vec_th[None, :])).real
                )
                B1 = 0.5 / (2 * d) * (
                    np.sum(dLpsi.conj() * (vec_th[:, None] * dpsi)).real
                    + np.sum(dLpsi.conj() * (dpsi * vec_th[None, :])).real
                )
                B2 = 0.25 / (2 * d) * (
                    np.sum(dpsi.conj() * (M_dd @ dpsi)).real
                    + np.sum(dpsi.conj() * (dpsi @ M_dd)).real
                )
                B_val += B1 + B2

            A_lim = A_val / th_norm
            B_lim = B_val / th_norm
            err_A = abs(A_lim - 2.0 * exact_G) / (2.0 * exact_G)
            err_B = abs(B_lim - 2.0 * exact_G2) / abs(2.0 * exact_G2)
            err_R = abs((B_lim / A_lim) - exact_ratio) / abs(exact_ratio)
            row.append((err_A, err_B, err_R))
        print(f"  1e-{exp_k:<2d}     | {row[0][0]:.3e}    {row[0][1]:.3e}    {row[0][2]:.3e}     | {row[1][0]:.3e}       {row[1][1]:.3e}   {row[1][2]:.3e}")


def kappa_em_p3(w: float, grid_n: int = 200) -> float:
    """Grid minimization of the exact 2x2 Erbar-Maas curvature on P_3(1, w)."""
    xs = np.geomspace(1e-4, 1e4, grid_n)
    zs = np.geomspace(1e-4, 1e4, grid_n)
    best_k = 1e9
    for x in xs:
        t1 = theta_log(x, 1.0)
        q1 = 0.5 * w * d1_theta_log(1.0, x)
        p1 = t1 + 0.5 * (x + 1.0) / x * t1 * t1 - q1
        for z in zs:
            t2 = theta_log(1.0, z)
            q2 = 0.5 * w * d1_theta_log(1.0, z)
            p2 = w * w * t2 + 0.5 * w * w * (z + 1.0) / z * t2 * t2 - q2
            B11 = p1 + q1 * z
            B22 = p2 + q2 * x
            B12 = 0.5 * w * (t1 + t2)
            a = B11 / t1
            d = B22 / (w * t2)
            b = B12 / math.sqrt(w * t1 * t2)
            k = 0.5 * ((a + d) - math.sqrt((a - d) ** 2 + 4.0 * b * b))
            if k < best_k:
                best_k = k
    return best_k


def run_p3_sign_flip_sweep():
    """Reproduce Figure 2(a): P_3(1, w) Bakry-Emery vs Erbar-Maas phase diagram and w*_EM."""
    print("\n=== Figure 2(a): Weighted Path P_3(1, w) Phase Diagram ===")
    for w in [1.0, 1.5, 2.0, 2.5, (13.0 + math.sqrt(105.0)) / 8.0, 3.0, 3.5, 4.0, 5.0, 6.0, 7.0, 8.0]:
        k_be = (3.0 * (1.0 + w) - math.sqrt(25.0 * w * w - 34.0 * w + 25.0)) / 4.0
        k_em = kappa_em_p3(w, grid_n=160)
        print(f"  w={w:7.4f} | kappa_BE={k_be:+.6f} | kappa_EM(probe)={k_em:+.6f}")
    # Bisection for zero crossing w*_EM in [6.0, 7.0]
    lo, hi = 6.0, 7.0
    for _ in range(12):
        mid = 0.5 * (lo + hi)
        if kappa_em_p3(mid, grid_n=140) > 0.0:
            lo = mid
        else:
            hi = mid
    print(f"  Estimated sign-flip upper endpoint w*_EM approx {0.5 * (lo + hi):.4f}")


def run_star_tree_em_probes():
    """Reproduce Figure 2(b): Unweighted Star Tree K_{1, m} kappa_BE vs kappa_EM for m=2..6."""
    print("\n=== Figure 2(b): Unweighted Star Tree K_{1, m}: kappa_BE vs kappa_EM ===")
    rng = np.random.default_rng(42)
    for m in range(2, 7):
        k_be = (3.0 - m) / 2.0
        best_k = 1e9
        samples = []
        for x in np.geomspace(1e-3, 1e3, 40):
            samples.append(np.full(m, x))
            for y in np.geomspace(1e-3, 1e3, 25):
                v = np.full(m, y)
                v[0] = x
                samples.append(v)
                if m >= 3:
                    v2 = np.full(m, y)
                    v2[0] = x
                    v2[1] = x
                    samples.append(v2)
        for _ in range(1500):
            samples.append(np.exp(rng.uniform(-5.0, 5.0, size=m)))

        for xs in samples:
            t = np.array([theta_log(1.0, x) for x in xs])
            t1_hub = np.array([d1_theta_log(1.0, x) for x in xs])
            t1_leaf = np.array([d1_theta_log(x, 1.0) for x in xs])
            L_hub = np.sum(xs - 1.0)
            diag_B2 = 0.5 * ((1.0 - xs) * t1_leaf + L_hub * t1_hub)
            B = np.diag(t + diag_B2) + 0.5 * (np.outer(t, np.ones(m)) + np.outer(np.ones(m), t))
            inv_sq = 1.0 / np.sqrt(t)
            M = (inv_sq[:, None] * B) * inv_sq[None, :]
            k_min = float(np.linalg.eigvalsh(M)[0])
            if k_min < best_k:
                best_k = k_min
        print(f"  K_{{1,{m}}}: kappa_BE = {k_be:+.4f}, kappa_EM (min over probes) = {best_k:+.6f}")


if __name__ == "__main__":
    run_nonabelian_m3_convergence()
    run_p3_sign_flip_sweep()
    run_star_tree_em_probes()
