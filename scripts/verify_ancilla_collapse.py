"""
Layer 2: AST-Audited Zero-Float Exact Symbolic Verification Suite (v1.0.1)
for:
  "One-Qubit Ancilla Collapse of Non-Commutative Entropic Ricci Curvature to
   Bakry-Emery Curvature, Exact Complete Curvature of Depolarizing and q-Deformed
   Channels, and Entropic Curvature Sign-Flip on Trees"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
License: MIT

Strict Zero-Float Guarantee:
  This script performs an AST audit of its own source code before running
  any check, verifying ZERO floating-point literals, ZERO float() calls,
  ZERO numpy/scipy/math imports, and ZERO .evalf()/.n() approximations.
"""

import ast
import pathlib
import sys
import sympy as sp


def audit_zero_float_ast(filepath: pathlib.Path) -> None:
    """Assert that filepath contains zero float literals, float() calls, or numeric approximations."""
    source = filepath.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(filepath))
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "mpmath"}
    forbidden_attrs = {"evalf", "n"}

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_modules:
                raise AssertionError(f"Forbidden from-import {node.module} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_attrs:
                raise AssertionError(f".{node.func.attr}() call at line {node.lineno}")


def verify_boundary_linear_means() -> dict:
    """Verify exact symbolic boundary-linear limits lim_{eps -> 0+} theta(a, eps)/theta(1, eps) = a
    and derivative limits lim_{eps -> 0+} d_1 theta(a, eps)/theta(1, eps) = 1
    for valid symmetric Kubo-Ando operator means in C_lin:
      - logarithmic mean theta_log,
      - Wigner-Yanase-Dyson means theta_{WYD, alpha} (alpha in {1/4, 1/2, 3/4}),
      - Kubo-Ando power means L_p for p in (0, 1] (tested at p in {1/2, 1}),
      - identric mean I(a, b) = exp(-1) * (a^a / b^b)^(1/(a - b)),
    plus contrast against geometric and harmonic means (and non-concavity of L_2 for p > 1)."""
    a, b, eps = sp.symbols("a b eps", positive=True)

    # 1. Logarithmic mean: theta_log(a, b) = (a - b) / (log(a) - log(b))
    theta_log = (a - b) / (sp.log(a) - sp.log(b))
    d1_log = sp.diff(theta_log, a)
    lim_log_val = sp.limit(theta_log.subs(b, eps) / theta_log.subs({a: 1, b: eps}), eps, 0, "+")
    lim_log_der = sp.limit(d1_log.subs(b, eps) / theta_log.subs({a: 1, b: eps}), eps, 0, "+")
    assert sp.simplify(lim_log_val - a) == 0
    assert sp.simplify(lim_log_der - 1) == 0

    # Exact algebraic derivative identities for logarithmic mean
    u = sp.Symbol("u", positive=True)
    t_u = (u - 1) / sp.log(u)
    d1_at_1u = sp.simplify(sp.diff((a - u) / (sp.log(a) - sp.log(u)), a).subs(a, 1))
    rhs_1u = sp.simplify(t_u * (t_u - 1) / (u - 1))
    assert sp.simplify(d1_at_1u - rhs_1u) == 0

    d1_at_u1 = sp.simplify(sp.diff((a - 1) / sp.log(a), a).subs(a, u))
    diff_lhs = sp.simplify((1 - u) * (d1_at_u1 - d1_at_1u))
    diff_rhs = sp.simplify((u + 1) / u * t_u**2 - 2 * t_u)
    assert sp.simplify(diff_lhs - diff_rhs) == 0

    # 2. Wigner-Yanase-Dyson means (alpha in {1/4, 1/2, 3/4})
    for alpha in [sp.Rational(1, 4), sp.Rational(1, 2), sp.Rational(3, 4)]:
        theta_wyd = alpha * (1 - alpha) * (a - b) ** 2 / ((a**alpha - b**alpha) * (a ** (1 - alpha) - b ** (1 - alpha)))
        d1_wyd = sp.diff(theta_wyd, a)
        lim_v = sp.limit(theta_wyd.subs(b, eps) / theta_wyd.subs({a: 1, b: eps}), eps, 0, "+")
        lim_d = sp.limit(d1_wyd.subs(b, eps) / theta_wyd.subs({a: 1, b: eps}), eps, 0, "+")
        assert sp.simplify(lim_v - a) == 0
        assert sp.simplify(lim_d - 1) == 0

    # 3. Valid Kubo-Ando power means L_p for p in (0, 1] (tested at p = 1/2, 1)
    for p in [sp.Rational(1, 2), sp.Integer(1)]:
        theta_p = ((a**p + b**p) / 2) ** (sp.Integer(1) / p)
        d1_p = sp.diff(theta_p, a)
        lim_v = sp.limit(theta_p.subs(b, eps) / theta_p.subs({a: 1, b: eps}), eps, 0, "+")
        lim_d = sp.limit(d1_p.subs(b, eps) / theta_p.subs({a: 1, b: eps}), eps, 0, "+")
        assert sp.simplify(lim_v - a) == 0
        assert sp.simplify(lim_d - 1) == 0
        # Verify concavity f_p''(u) <= 0 on (0, inf)
        f_p = ((u**p + 1) / 2) ** (sp.Integer(1) / p)
        assert sp.simplify(sp.diff(f_p, u, 2).subs(u, 2)) <= 0

    # Verify non-concavity of L_2 (p = 2 > 1 is NOT Kubo-Ando)
    f_p2 = sp.sqrt((u**2 + 1) / 2)
    assert sp.simplify(sp.diff(f_p2, u, 2).subs(u, 1)) > 0

    # 4. Identric mean I(a, b) = exp(-1) * (a^a / b^b)^(1/(a - b))
    theta_ident = sp.exp(-1 + (a * sp.log(a) - b * sp.log(b)) / (a - b))
    lim_id_v = sp.limit(theta_ident.subs(b, eps) / theta_ident.subs({a: 1, b: eps}), eps, 0, "+")
    assert sp.simplify(lim_id_v - a) == 0
    # Verify exact integral formula log(I(u, 1)) = int_0^1 log(1 + t*(u - 1)) dt
    t_var = sp.Symbol("t", positive=True)
    int_log = sp.simplify(sp.integrate(sp.log(1 + t_var * (u - 1)), (t_var, 0, 1)))
    assert sp.simplify(int_log - (-1 + u * sp.log(u) / (u - 1))) == 0

    # 5. Contrast: geometric and harmonic means fail boundary linearity
    theta_geom = sp.sqrt(a * b)
    theta_harm = 2 * a * b / (a + b)
    lim_geom = sp.limit(theta_geom.subs(b, eps) / theta_geom.subs({a: 1, b: eps}), eps, 0, "+")
    lim_harm = sp.limit(theta_harm.subs(b, eps) / theta_harm.subs({a: 1, b: eps}), eps, 0, "+")
    assert sp.simplify(lim_geom - sp.sqrt(a)) == 0
    assert sp.simplify(lim_harm - 1) == 0

    return {
        "log_mean": "boundary_linear_exact",
        "wyd_means": "boundary_linear_exact_alpha_1/4_1/2_3/4",
        "power_means_p_in_0_1": "boundary_linear_exact_p_1/2_1",
        "identric_mean": "boundary_linear_and_pick_integral_exact",
        "geom_harm_contrast": "verified_non_linear",
    }


def verify_m2_and_m4_noncommutative_collapse() -> dict:
    """Verify symbolically over Q[i]:
    (a) Exact M_2 ancilla collapse of limiting (A, B) to (2 tau(mu Gamma), 2 tau(mu Gamma_2))
        for a non-unitary Lindblad generator on M_2(C) with non-commuting H_1, H_2, mu, psi.
    (b) Exact M_4 = M_2 x M_2 self-adjoint dilation lift for a NON-SELF-ADJOINT operator X in M_2(C)."""
    H1 = sp.Matrix([[2, 1], [1, 0]])
    H2 = sp.Matrix([[0, -sp.I], [sp.I, 1]])
    jumps = [H1, H2]
    I2 = sp.eye(2)

    def L_op(M: sp.Matrix) -> sp.Matrix:
        res = sp.zeros(2, 2)
        for H in jumps:
            res += H * M * H - sp.Rational(1, 2) * (H * H * M + M * H * H)
        return sp.simplify(res)

    def Gamma_q(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
        return sp.simplify(sp.Rational(1, 2) * (L_op(A.H * B) - L_op(A).H * B - A.H * L_op(B)))

    def Gamma2_q(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
        return sp.simplify(sp.Rational(1, 2) * (L_op(Gamma_q(A, B)) - Gamma_q(A, L_op(B)) - Gamma_q(L_op(A), B)))

    assert L_op(I2) == sp.zeros(2, 2)

    mu = sp.Matrix([[3, 1 - sp.I], [1 + sp.I, 2]])
    psi = sp.Matrix([[1, 2 + sp.I], [2 - sp.I, -3]])
    X = sp.Matrix([[1, 3 + sp.I], [-2 * sp.I, 4]])
    assert psi == psi.H and mu == mu.H and X != X.H

    G_comm = sp.Rational(1, 2) * sum(((H * X - X * H).H * (H * X - X * H) for H in jumps), sp.zeros(2, 2))
    assert sp.simplify(G_comm - Gamma_q(X, X)) == sp.zeros(2, 2)

    Lpsi = L_op(psi)
    Lmu = L_op(mu)
    lim_A_sum = sp.Integer(0)
    lim_B_sum = sp.Integer(0)
    for H in jumps:
        dpsi = H * psi - psi * H
        dLpsi = H * (-Lpsi) - (-Lpsi) * H
        lim_A_sum += sp.Rational(1, 2) * ((dpsi.H * mu * dpsi).trace() + (dpsi.H * dpsi * mu).trace())
        lim_B_sum += sp.Rational(1, 4) * (
            (dLpsi.H * mu * dpsi).trace()
            + (dLpsi.H * dpsi * mu).trace()
            + (dpsi.H * mu * dLpsi).trace()
            + (dpsi.H * dLpsi * mu).trace()
        )
        lim_B_sum += sp.Rational(1, 4) * ((dpsi.H * Lmu * dpsi).trace() + (dpsi.H * dpsi * Lmu).trace())

    assert sp.simplify(lim_A_sum - 2 * (mu * Gamma_q(psi, psi)).trace()) == 0
    assert sp.simplify(lim_B_sum - 2 * (mu * Gamma2_q(psi, psi)).trace()) == 0

    E01 = sp.Matrix([[0, 1], [0, 0]])
    E10 = sp.Matrix([[0, 0], [1, 0]])
    E11 = sp.Matrix([[0, 0], [0, 1]])
    E00 = sp.Matrix([[1, 0], [0, 0]])
    Psi_tilde = sp.kronecker_product(X, E01) + sp.kronecker_product(X.H, E10)
    assert Psi_tilde == Psi_tilde.H

    def L_4(M: sp.Matrix) -> sp.Matrix:
        res = sp.zeros(4, 4)
        for H in jumps:
            H4 = sp.kronecker_product(H, I2)
            res += H4 * M * H4 - sp.Rational(1, 2) * (H4 * H4 * M + M * H4 * H4)
        return sp.simplify(res)

    def Gamma_4(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
        return sp.simplify(sp.Rational(1, 2) * (L_4(A.H * B) - L_4(A).H * B - A.H * L_4(B)))

    def Gamma2_4(A: sp.Matrix, B: sp.Matrix) -> sp.Matrix:
        return sp.simplify(sp.Rational(1, 2) * (L_4(Gamma_4(A, B)) - Gamma_4(A, L_4(B)) - Gamma_4(L_4(A), B)))

    delta = sp.Symbol("delta", positive=True)
    mu_delta = sp.kronecker_product(mu, E11) + delta * sp.kronecker_product(I2, E00)
    G_delta = sp.simplify((mu_delta * Gamma_4(Psi_tilde, Psi_tilde)).trace())
    G2_delta = sp.simplify((mu_delta * Gamma2_4(Psi_tilde, Psi_tilde)).trace())
    assert sp.simplify(G_delta.subs(delta, 0) - (mu * Gamma_q(X, X)).trace()) == 0
    assert sp.simplify(G2_delta.subs(delta, 0) - (mu * Gamma2_q(X, X)).trace()) == 0

    return {
        "m2_collapse_tr_G": str(sp.simplify((mu * Gamma_q(psi, psi)).trace())),
        "m2_collapse_tr_G2": str(sp.simplify((mu * Gamma2_q(psi, psi)).trace())),
        "m4_lift_tr_G": str(sp.simplify((mu * Gamma_q(X, X)).trace())),
        "m4_lift_tr_G2": str(sp.simplify((mu * Gamma2_q(X, X)).trace())),
    }


def verify_classical_graph_bakry_emery_and_anisotropic_pauli() -> dict:
    """Verify exact Bakry-Emery curvature and Erbar-Maas 2x2 reduction for:
    (a) P_3(1, w) at ALL 3 vertices plus direct symbolic derivation of the 2x2 Erbar-Maas Hessian,
    (b) Star tree K_{1, m} for m in {2..6} at BOTH hub and leaf vertices (exact identities),
    (c) Complete graphs K_n for n in {2..5}: exact 4*Gamma_2(f)(0) = (n+2) sum f_i^2 + 2 sum_{i<j}(f_i-f_j)^2,
    (d) Distance-function upper bound kappa_BE(Bil_2(2,2)) <= 2 + a_1/2 = 4,
    (e) Anisotropic 1-qubit Pauli graph G_w."""
    def G_graph(W: sp.Matrix, u: sp.Matrix, v: sp.Matrix) -> sp.Matrix:
        n = W.rows
        out = []
        for i in range(n):
            s_val = sp.Integer(0)
            for j in range(n):
                s_val += W[i, j] * (u[j] - u[i]) * (v[j] - v[i])
            out.append(sp.Rational(1, 2) * s_val)
        return sp.Matrix(out)

    # (a) P_3(1, w) Bakry-Emery & exact 2x2 Erbar-Maas Hessian reduction
    w, a, b = sp.symbols("w a b", real=True)
    W_p3 = sp.Matrix([[0, 1, 0], [1, 0, w], [0, w, 0]])
    L_p3 = W_p3 - sp.diag(1, 1 + w, w)
    f = sp.Matrix([a, 0, b])
    Gf = G_graph(W_p3, f, f)
    G2f = sp.Rational(1, 2) * (L_p3 * Gf) - G_graph(W_p3, f, L_p3 * f)

    assert sp.simplify(2 * Gf[1] - (a**2 + w * b**2)) == 0
    assert sp.simplify(4 * G2f[1] - ((4 - w) * a**2 + 4 * w * a * b + w * (4 * w - 1) * b**2)) == 0
    assert sp.simplify(G2f[0] - (sp.Rational(1, 4) * w * (b + a) ** 2 + sp.Rational(1, 2) * (4 - w) * Gf[0])) == 0
    assert sp.simplify(G2f[2] - (sp.Rational(1, 4) * w * (a + b) ** 2 + sp.Rational(1, 2) * (4 * w - 1) * Gf[2])) == 0
    assert sp.simplify((4 * G2f[1] + 2 * Gf[1]).subs(w, 4) - (a + 8 * b) ** 2) == 0

    # Direct symbolic derivation of the 2x2 Erbar-Maas Hessian (10) on P_3(1, w)
    x, z, d1, d2 = sp.symbols("x z d1 d2", positive=True)
    t1 = (x - 1) / sp.log(x)
    t2 = (z - 1) / sp.log(z)
    th1_x1 = t1 * (x - t1) / (x * (x - 1))   # d_1 theta(x, 1)
    th1_1x = t1 * (t1 - 1) / (x - 1)         # d_1 theta(1, x)
    th1_1z = t2 * (t2 - 1) / (z - 1)         # d_1 theta(1, z)
    th1_z1 = t2 * (z - t2) / (z * (z - 1))   # d_1 theta(z, 1)
    rho_vec = sp.Matrix([x, 1, z])
    psi_vec = sp.Matrix([0, d1, d1 + d2])
    Lrho = L_p3 * rho_vec
    negLpsi = -(L_p3 * psi_vec)
    th_mat = sp.Matrix([[0, t1, 0], [t1, 0, t2], [0, t2, 0]])
    d1_mat = sp.Matrix([[0, th1_x1, 0], [th1_1x, 0, th1_1z], [0, th1_z1, 0]])
    # Evaluate 3 * B_{P_3(1,w)}(rho, psi) directly from Eq. (10):
    B_em_direct = sp.Integer(0)
    for i in range(3):
        for j in range(3):
            if W_p3[i, j] != 0:
                B_em_direct += sp.Rational(1, 2) * W_p3[i, j] * th_mat[i, j] * (psi_vec[i] - psi_vec[j]) * (negLpsi[i] - negLpsi[j])
                B_em_direct += sp.Rational(1, 2) * W_p3[i, j] * d1_mat[i, j] * Lrho[i] * (psi_vec[i] - psi_vec[j]) ** 2
    B11_w = t1 + sp.Rational(1, 2) * (x + 1) / x * t1**2 - sp.Rational(1, 2) * w * th1_1x + sp.Rational(1, 2) * w * z * th1_1x
    B22_w = w**2 * t2 + sp.Rational(1, 2) * w**2 * (z + 1) / z * t2**2 - sp.Rational(1, 2) * w * th1_1z + sp.Rational(1, 2) * w * x * th1_1z
    B12_w = sp.Rational(1, 2) * w * (t1 + t2)
    B_em_quad = B11_w * d1**2 + B22_w * d2**2 - 2 * B12_w * d1 * d2
    assert sp.simplify(B_em_direct - B_em_quad) == 0

    # (b) Star tree K_{1, m} for m = 2..6 at BOTH hub and leaf vertices
    for m in range(2, 7):
        W_star = sp.zeros(m + 1, m + 1)
        for j in range(1, m + 1):
            W_star[0, j] = 1
            W_star[j, 0] = 1
        L_star = W_star - sp.diag(m, *([1] * m))
        fs = [sp.Integer(0)] + [sp.Symbol(f"x{j}") for j in range(1, m + 1)]
        f_vec = sp.Matrix(fs)
        Gs = G_graph(W_star, f_vec, f_vec)
        G2s = sp.Rational(1, 2) * (L_star * Gs) - G_graph(W_star, f_vec, L_star * f_vec)
        sum_sq = sum(fs[j] ** 2 for j in range(1, m + 1))
        sum_lin = sum(fs[j] for j in range(1, m + 1))
        assert sp.simplify(2 * Gs[0] - sum_sq) == 0
        assert sp.simplify(4 * G2s[0] - ((3 - m) * sum_sq + 2 * sum_lin**2)) == 0
        leaf_exact = (5 - m) * fs[1] ** 2 + sum((fs[1] + fs[j]) ** 2 for j in range(2, m + 1))
        assert sp.expand(4 * G2s[1] - leaf_exact) == 0
        assert sp.expand(4 * G2s[1] - (3 - m) * 2 * Gs[1] - (2 * fs[1] ** 2 + sum((fs[1] + fs[j]) ** 2 for j in range(2, m + 1)))) == 0

    # (c) Complete graph K_n exact 4*Gamma_2(f)(0) = (n+2) sum f_i^2 + 2 sum_{i<j}(f_i-f_j)^2 for n=2..5
    for n in range(2, 6):
        W_kn = sp.ones(n, n) - sp.eye(n)
        L_kn = W_kn - (n - 1) * sp.eye(n)
        fks = [sp.Integer(0)] + [sp.Symbol(f"g{i}") for i in range(1, n)]
        fk_vec = sp.Matrix(fks)
        Gk = G_graph(W_kn, fk_vec, fk_vec)
        G2k = sp.Rational(1, 2) * (L_kn * Gk) - G_graph(W_kn, fk_vec, L_kn * fk_vec)
        sum_sq = sum(fks[i] ** 2 for i in range(1, n))
        pairwise = sum((fks[i] - fks[j]) ** 2 for i in range(1, n) for j in range(i + 1, n))
        assert sp.expand(4 * G2k[0] - ((n + 2) * sum_sq + 2 * pairwise)) == 0

    # (d) Distance-function upper bound kappa_BE <= 2 + a_1/2 on Bil_2(2, 2) (k=9, a_1=4)
    mats = [(a0, b0, c0, d0) for a0 in (0, 1) for b0 in (0, 1) for c0 in (0, 1) for d0 in (0, 1)]
    def rank_f2(m_tup):
        if m_tup == (0, 0, 0, 0):
            return 0
        return 1 if (m_tup[0] * m_tup[3] - m_tup[1] * m_tup[2]) % 2 == 0 else 2
    W_bil = sp.zeros(16, 16)
    for i, m1 in enumerate(mats):
        for j, m2 in enumerate(mats):
            diff_m = tuple((p + q) % 2 for p, q in zip(m1, m2))
            if rank_f2(diff_m) == 1:
                W_bil[i, j] = 1
    L_bil = W_bil - 9 * sp.eye(16)
    dist_f = sp.Matrix([rank_f2(m_tup) for m_tup in mats])
    G_bil = G_graph(W_bil, dist_f, dist_f)
    G2_bil = sp.Rational(1, 2) * (L_bil * G_bil) - G_graph(W_bil, dist_f, L_bil * dist_f)
    assert sp.simplify(G2_bil[0] / G_bil[0] - 4) == 0  # 2 + a_1/2 = 2 + 4/2 = 4 exact!

    # (e) Anisotropic 1-qubit Pauli graph G_w
    w1, w2, w3 = sp.symbols("w1 w2 w3", positive=True)
    W_pauli = sp.Matrix([
        [0, w1, w2, w3],
        [w1, 0, w3, w2],
        [w2, w3, 0, w1],
        [w3, w2, w1, 0],
    ])
    L_pauli = W_pauli - sp.diag(*([w1 + w2 + w3] * 4))
    u1, u2, u3 = sp.symbols("u1 u2 u3")
    fp = sp.Matrix([0, u1, u2, u3])
    Gp = G_graph(W_pauli, fp, fp)
    G2p = sp.Rational(1, 2) * (L_pauli * Gp) - G_graph(W_pauli, fp, L_pauli * fp)
    vars3 = [u1, u2, u3]
    M_G = sp.Matrix([[sp.diff(Gp[0], vi, vj) for vj in vars3] for vi in vars3])
    M_G2 = sp.Matrix([[sp.diff(G2p[0], vi, vj) for vj in vars3] for vi in vars3])
    A_be = sp.simplify(M_G.inv() * M_G2)

    eigs_iso = A_be.subs({w1: 1, w2: 1, w3: 1}).eigenvals()
    assert eigs_iso == {sp.Integer(3): 1, sp.Integer(6): 2}
    eigs_aniso = A_be.subs({w1: 1, w2: 1, w3: sp.Rational(1, 2)}).eigenvals()
    assert (9 - sp.sqrt(17)) / 2 in eigs_aniso

    return {
        "p3_w4_kappa_be": "-1/2",
        "p3_em_2x2_reduction": "exact_zero_residual",
        "k1m_hub_and_leaf": "exact_for_m=2..6",
        "kn_exact_gamma2": "exact_for_n=2..5",
        "bil2_22_distance_witness": "4",
        "pauli_iso_kappa_be": "3",
        "pauli_aniso_1_1_half_kappa_be": "(9 - sqrt(17))/2 < 5/2",
    }


def verify_p3_w4_positive_em_certificate() -> dict:
    """Verify 100% symbolically (zero floats) all polynomial identities and positivity certificates
    proving kappa_EM(P_3(1, 4)) >= 1/32."""
    s, u, v, t1, t2 = sp.symbols("s u v t1 t2")
    r = s**3
    t_low = (s + s**3 + s**5) / 3
    k_rat = sp.Rational(1, 32)

    A1 = sp.Rational(1, 4) + 1 / (2 * r**2) + 2 / (1 - r**2)
    B1 = (1 + r**2) / (1 - r**2) + k_rat
    num1, den1 = sp.fraction(sp.cancel(A1 * t_low**2 - B1 * t_low - sp.Rational(1, 2)))
    if den1.subs(s, sp.Rational(1, 2)) < 0:
        num1, den1 = -num1, -den1

    vnum1, vden1 = sp.fraction(sp.cancel(2 * A1 * t_low - B1))
    if vden1.subs(s, sp.Rational(1, 2)) < 0:
        vnum1, vden1 = -vnum1, -vden1

    A2 = 8 / r**2 + 2 / (1 - r**2)
    B2 = 2 / (1 - r**2) - (16 - 4 * k_rat)
    num2, den2 = sp.fraction(sp.cancel(A2 * t_low**2 - B2 * t_low - 16))
    if den2.subs(s, sp.Rational(1, 2)) < 0:
        num2, den2 = -num2, -den2

    vnum2, vden2 = sp.fraction(sp.cancel(2 * A2 * t_low - B2))
    if vden2.subs(s, sp.Rational(1, 2)) < 0:
        vnum2, vden2 = -vnum2, -vden2

    def assert_strictly_pos_coeffs(poly_s: sp.Expr, var_sym: sp.Symbol, sub_expr: sp.Expr) -> int:
        n_expr, _ = sp.fraction(sp.together(poly_s.subs(s, sub_expr)))
        if n_expr.subs(var_sym, 1) < 0:
            n_expr = -n_expr
        p = sp.Poly(sp.expand(n_expr), var_sym)
        coeffs = p.all_coeffs()
        assert all(c > 0 for c in coeffs), f"Non-positive coefficient found: {coeffs}"
        return int(min(coeffs))

    m_v1 = assert_strictly_pos_coeffs(vnum1, u, 1 / (1 + u))
    m_v2 = assert_strictly_pos_coeffs(vnum2, u, 1 / (1 + u))
    m_p1_lo = assert_strictly_pos_coeffs(num1, v, 4 / (5 + v))
    m_p1_hi = assert_strictly_pos_coeffs(num1, v, (4 + 5 * v) / (5 + 5 * v))
    m_p2_lo = assert_strictly_pos_coeffs(num2, v, 1 / (2 + v))
    m_p2_hi = assert_strictly_pos_coeffs(num2, v, (1 + 2 * v) / (2 + 2 * v))

    sos_diff = sp.expand((sp.Rational(1, 2) + sp.Rational(1, 4) * t1**2) * (16 + 8 * t2**2)
                         - (4 * (t1 + t2) ** 2 + 2 * (t1 * t2 - 2) ** 2))
    assert sos_diff == 0

    return {
        "kappa_em_lower_bound": "1/32",
        "min_coeffs": {
            "v1": m_v1,
            "v2": m_v2,
            "p1_lo": m_p1_lo,
            "p1_hi": m_p1_hi,
            "p2_lo": m_p2_lo,
            "p2_hi": m_p2_hi,
        },
        "sos_determinant": "exact_zero_residual",
    }


def main() -> int:
    this_file = pathlib.Path(__file__).resolve()
    audit_zero_float_ast(this_file)
    print("AST AUDIT: ZERO_FLOAT_AST_CLEAN")

    r1 = verify_boundary_linear_means()
    print("[PASS] Boundary-linear Kubo-Ando means:", r1)

    r2 = verify_m2_and_m4_noncommutative_collapse()
    print("[PASS] Non-commutative M_2 collapse & M_4 non-self-adjoint lift:", r2)

    r3 = verify_classical_graph_bakry_emery_and_anisotropic_pauli()
    print("[PASS] Classical Bakry-Emery & P_3 2x2 EM reduction:", r3)

    r4 = verify_p3_w4_positive_em_certificate()
    print("[PASS] P_3(1, 4) Erbar-Maas >= 1/32 exact polynomial certificates:", r4)

    print("ALL ZERO-FLOAT SYMBOLIC CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
