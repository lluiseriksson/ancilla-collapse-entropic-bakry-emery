# One-Qubit Ancilla Collapse of Non-Commutative Entropic Ricci Curvature to Bakry–Émery Curvature

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Paper:** `paper/main.tex` (compiled to `paper/main.pdf`, CC-BY-4.0)  
**Code & Formal Proofs:** MIT License (`LICENSE`)

## Overview

Does non-commutative (complete) entropic Ricci curvature $\kappa_{\mathrm{CM}}^{\mathrm{cb}}$ in the sense of Carlen–Maas, Datta–Rouzé, and Wirth–Zhang dominate, lag behind, or remain incomparable to discrete Bakry–Émery curvature $\kappa_{\mathrm{BE}}$? Without ancillas, the two notions are well known to be incomparable: on complete graphs $K_n$ and finite trees such as the unweighted star $K_{1,4}$ or the weighted path $P_3(1,4)$, the classical Erbar–Maas entropic curvature $\kappa_{\mathrm{EM}}$ strictly exceeds $\kappa_{\mathrm{BE}}$—and can even remain strictly positive when $\kappa_{\mathrm{BE}} < 0$.

This work proves that tensoring by a **single qubit ancilla** $M_2(\mathbb{C})$ collapses this separation universally:

1. **Universal One-Qubit Ancilla Collapse (Theorem 1).** For every finite-dimensional tracial GNS-symmetric quantum Markov semigroup $(\mathcal{M}, \tau, \mathcal{L})$ (including every finite weighted graph) and every symmetric Kubo–Ando operator mean $\theta$ whose representing operator-monotone function $f(x)=\theta(x,1)$ is regularly varying of index $1$ at $+\infty$ (covering the Carlen–Maas logarithmic mean, all Wigner–Yanase–Dyson means $\alpha\in(0,1)$, all power means $L_p$ with $p>0$, and the identric mean),
   $$\kappa_{\theta}^{\mathrm{cb}}(\mathcal{L}) \;\le\; \kappa_{\theta}\!\big(\mathcal{L}\otimes\mathrm{id}_{M_2}\big) \;\le\; \kappa_{\mathrm{BE}}^{\mathrm{sa}}(\mathcal{L}).$$
   Using a two-qubit self-adjoint block-off-diagonal dilation $M_4 = M_2 \otimes M_2$ removes the self-adjointness restriction on the observable $X\in\mathcal{M}$, yielding $\kappa_{\theta}(\mathcal{L}\otimes\mathrm{id}_{M_4}) \le \kappa_{\mathrm{BE}}(\mathcal{L})$ and unconditionally $\kappa_{\theta}^{\mathrm{cb}}(\mathcal{L}) \le \kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L})$. In particular, complete entropic curvature positivity implies Bakry–Émery positivity.

2. **Exact Complete Carlen–Maas Curvature of Complete Graphs, Depolarizing Channels, and $q$-Deformed Schemes (Theorems 2–3).** Combining Theorem 1 with the Lieb–Bochner lower bound closes Open Problem 8.1 of Eriksson (`ARR-2026-6RQ26PJ1H997STG2`):
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(K_n) = \kappa_{\mathrm{CM}}(K_n\otimes\mathrm{id}_{M_2}) = \kappa_{\mathrm{BE}}(K_n) = \frac{n+2}{2}$ for all $n \ge 2$ (stabilizing at $m=2$).
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_{\mathrm{dep}, d}) = \frac{d^2+2}{2} = \big(\frac{1}{2}+\frac{1}{d^2}\big)\lambda_1$ for all $d \ge 2$ (closing the $d=2$ gap $[3,\frac{10}{3}]$ to exact $3$), and identically for unit-weight $1$-local $n$-qudit depolarizing noise $\mathcal{L}_{1\text{-loc}}^{(d,n)}$.
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_S) = \kappa_{\mathrm{CM}}^{\mathrm{cb}}(G_S) = \kappa_{\mathrm{BE}}(G_S) = 2 + \frac{a_1(S)}{2}$ across all three additive $q$-deformed classical association schemes $\mathrm{Bil}_q(d,e)$, $\mathrm{Alt}_q(n)$, and $\mathrm{Her}_{q^2}(n)$.
   - For anisotropic $1$-qubit Pauli semigroups $\mathcal{L}_w$, $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_w) \le \min(\lambda_1, \kappa_{\mathrm{BE}}(G_w))$, strictly improving the prior witness $\mu_{\min}(w)$ (e.g., at $w=(1,1,\frac{1}{2})$: $\frac{9-\sqrt{17}}{2}\approx 2.4384 < \frac{5}{2}$).

3. **Ancilla-Induced Entropic Curvature Sign-Flip on Trees (Theorem 4).** On the 3-vertex weighted path $P_3(1,4)$, an elementary, float-free, Lean-4-certified algebraic proof establishes
   $$\kappa_{\mathrm{EM}}\!\big(P_3(1,4)\big) \;\ge\; \frac{1}{32} \;>\; 0 \;>\; -\frac{1}{2} \;=\; \kappa_{\mathrm{BE}}\!\big(P_3(1,4)\big) \;\ge\; \kappa_{\mathrm{CM}}\!\big(P_3(1,4)\otimes\mathrm{id}_{M_2}\big) \;\ge\; \kappa_{\mathrm{CM}}^{\mathrm{cb}}\!\big(P_3(1,4)\big),$$
   showing that a single qubit ancilla flips strict positivity of entropic Ricci curvature to strict negativity. Numerical diagnostics indicate the same sign-flip on the unweighted 5-vertex and 6-vertex stars $K_{1,4}$ and $K_{1,5}$.

## Verification Architecture

- **Layer 1 — Standalone Zero-Mathlib Lean 4.36.0 (`lean/AncillaCollapseRicci.lean`, `lean/AuditAxioms.lean`):**
  Formally verifies the power-series induction inequality $3\cdot 9^k > 2(2k+1)\cdot 4^k$, a general homogeneous polynomial substitution engine (`evalH_substH`, `evalH_pos_of_allPos`), the four positivity certificates proving $\kappa_{\mathrm{EM}}(P_3(1,4)) \ge \frac{1}{32}$ on all rational $s\in(0,1)$, the separable sum-of-squares determinant identity, the exact Pythagorean Bakry–Émery curvature $-\frac{1}{2}$ of $P_3(1,4)$ and $\frac{3-m}{2}$ of $K_{1,m}$, the anisotropic Pauli improvement, and the concrete $M_2(\mathbb{Z})$ Lindblad carré du champ and Bochner collapse identities. Zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`.
- **Layer 2 — AST-Audited Zero-Float Exact Symbolic Suite (`scripts/verify_ancilla_collapse.py`, `tests/test_ancilla_collapse.py`):**
  Self-audits its own AST (`ZERO_FLOAT_AST_CLEAN`) and verifies over exact $\mathbb{Q}[i]$ and symbolic rings: boundary-linear limits for logarithmic, WYD, and power means (plus geometric/harmonic contrast), the $M_2$ collapse and $M_4$ non-self-adjoint dilation lift on non-unitary Lindblad generators, exact Bakry–Émery curvature of $P_3(1,w)$, $K_{1,m}$, and $G_w$, and all $P_3(1,4)$ polynomial certificates.
- **Layer 3 — Analytical Proofs (`paper/main.tex`):**
  Full operator-algebraic proof of Theorem 1 (including automatic derivative convergence via concavity of Kubo–Ando means), Theorems 2–3, and the continuous-argument closure of Theorem 4.
- **Layer 4 — Strictly Separated Floating-Point Diagnostics (`scripts/exploratory_ancilla_collapse_probes.py`):**
  Numerical convergence rates on random non-abelian non-unitary Lindblad generators in $M_3(\mathbb{C})$ (logarithmic $O(1/\ln(1/\varepsilon))$ vs. WYD $O(\varepsilon^{1/2})$) and phase diagrams for $P_3(1,w)$ and $K_{1,m}$.

## Reproducibility

```bash
# Layer 2: AST-audited zero-float SymPy verifier + pytest
python scripts/verify_ancilla_collapse.py
pytest -v

# Layer 1: Standalone Lean 4.36.0 compilation and axiom audit
lean -DwarningAsError=true -o lean/AncillaCollapseRicci.olean lean/AncillaCollapseRicci.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean

# Layer 4: Exploratory floating-point convergence diagnostics (optional)
python scripts/exploratory_ancilla_collapse_probes.py
```

## AI Assistance & Attribution Disclosure

The research synthesis, symbolic verification scripts, Lean 4 formalization, and manuscript drafting were carried out with assistance from Google Antigravity, with full independent verification via the deterministic Lean 4.36.0 kernel, AST-audited zero-float SymPy checks, and automated CI.
