"""
Layer 4: Strictly Separated Floating-Point Exploratory & Convergence Diagnostics
(Not part of the formal proof certificate; used for numerical sanity checks,
convergence-rate plots, and phase-diagram coordinates in Figures 1 and 2.)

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
    """Verify M_2 ancilla collapse convergence as eps -> 0+ for a random non-unitary
    GNS-symmetric Lindblad generator on M_3(C) under BOTH logarithmic and WYD (alpha=1/2) means."""
    rng = np.random.default_rng(20261203)
    d = 3
    jumps = []
    for _ in range(3):
        A = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
        H = 0.5 * (A + A.conj().T)
        jumps.append(H)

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
    mu = mu / np.trace(mu).real * d  # normalized trace tau(mu) = 1
    C = rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))
    psi = 0.5 * (C + C.conj().T)

    exact_G = (np.trace(mu @ Gamma(psi, psi)) / d).real
    exact_G2 = (np.trace(mu @ Gamma2(psi, psi)) / d).real
    exact_ratio = exact_G2 / exact_G
    print(f"Non-abelian M_3(C) non-unitary Lindblad exact: tau(mu Gamma)={exact_G:.6f}, tau(mu Gamma_2)={exact_G2:.6f}, ratio={exact_ratio:.6f}")

    # Eigen-decomposition of mu for exact Frechet derivative D Lambda_theta(rho_eps)[L rho_eps]
    evals, U = np.linalg.eigh(mu)
    # Transform all operators into eigenbasis of mu
    Lmu_e = U.conj().T @ L_op(mu) @ U
    Lpsi_e = U.conj().T @ L_op(psi) @ U
    dpsi_list = [U.conj().T @ (H @ psi - psi @ H) @ U for H in jumps]
    dLpsi_list = [U.conj().T @ (H @ (-L_op(psi)) - (-L_op(psi)) @ H) @ U for H in jumps]

    print("\n  eps       | log err(A)   log err(B)   log ratio_err | WYD(1/2) err(A) WYD err(B)  WYD ratio_err")
    for name, th, d1th in [("log", theta_log, d1_theta_log), ("wyd", theta_wyd, d1_theta_wyd)]:
        pass

    for exp_k in [1, 2, 3, 4, 6, 8, 10]:
        eps = 10.0 ** (-exp_k)
        row = []
        for th, d1th in [(theta_log, d1_theta_log), (theta_wyd, d1_theta_wyd)]:
            # rho_eps = (2/(1+eps)) * (mu x |0><0| + eps I x |1><1|)
            scale = 2.0 / (1.0 + eps)
            lam = scale * evals
            eps_s = scale * eps
            th_norm = th(1.0, eps)
            # Divided differences on |0><1| block: D_1 theta(lam_a, lam_b; eps_s)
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
                # Action: (1/2) * (1/(2d)) * [ Tr(dpsi^* diag(vec_th) dpsi) + Tr(dpsi^* dpsi diag(vec_th)) ]
                A_val += 0.5 / (2 * d) * (
                    np.sum(dpsi.conj() * (vec_th[:, None] * dpsi)).real
                    + np.sum(dpsi.conj() * (dpsi * vec_th[None, :])).real
                )
                # Bochner first term: (1/2) Re Tr(d(-Lpsi)^* Lambda(dpsi))
                B1 = 0.5 / (2 * d) * (
                    np.sum(dLpsi.conj() * (vec_th[:, None] * dpsi)).real
                    + np.sum(dLpsi.conj() * (dpsi * vec_th[None, :])).real
                )
                # Bochner second term: (1/4) Tr(dpsi^* (D Lambda[L rho]) dpsi)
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


def run_star_tree_em_probes():
    """Compute approximate kappa_EM(K_{1, m}) vs exact kappa_BE(K_{1, m}) = (3-m)/2 for m=2..6."""
    print("\n=== Unweighted Star Tree K_{1, m}: kappa_BE vs kappa_EM ===")
    rng = np.random.default_rng(42)
    for m in range(2, 7):
        k_be = (3.0 - m) / 2.0
        best_k = 1e9
        # Sample positive leaf vectors (hub = 1) using both random and structured symmetric/asymmetric profiles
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
            # L rho at leaf i is 1 - x_i; at hub 0 is sum_j (x_j - 1)
            L_hub = np.sum(xs - 1.0)
            # Edge differences d_i = psi_i - psi_0 (i = 1..m):
            # ||psi||^2 = sum_i t_i d_i^2
            # (-L psi)_i = d_i, (-L psi)_0 = -sum_j d_j => (-L psi)_i - (-L psi)_0 = d_i + sum_j d_j
            # B^{(1)} = sum_i t_i d_i (d_i + sum_j d_j) = sum_i t_i d_i^2 + (sum_i t_i d_i)(sum_j d_j)
            # Symmetric matrix for B^{(1)}: diag(t) + 0.5*(t 1^T + 1 t^T)
            # B^{(2)} diagonal entry i: 0.5 * [ (1 - x_i) t1_leaf[i] + L_hub * t1_hub[i] ]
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
    run_star_tree_em_probes()
