# One-Qubit Ancilla Collapse of Non-Commutative Entropic Ricci Curvature to Bakry–Émery Curvature

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**Paper:** `paper/main.tex` (compiled to `paper/main.pdf`, CC-BY-4.0)  
**Code & Formal Proofs:** MIT License (`LICENSE`)

## Overview

Without auxiliary matrix systems, discrete entropic Ricci curvature $\kappa_{\mathrm{EM}}$ (Erbar–Maas, Mielke) and its non-commutative Carlen–Maas counterpart $\kappa_{\mathrm{CM}}$ are incomparable to discrete Bakry–Émery curvature $\kappa_{\mathrm{BE}}$: on complete graphs $K_n$ ($n\ge 3$), depolarizing channels, and weighted paths such as $P_3(1,4)$, entropic curvature strictly exceeds $\kappa_{\mathrm{BE}}$ and can remain strictly positive when $\kappa_{\mathrm{BE}} < 0$.

This work proves that tensoring by a **single qubit ancilla** $M_2(\mathbb{C})$ collapses this separation universally:

1. **Universal One-Qubit Ancilla Collapse (Theorem 3.1 & Proposition 3.2).** For every finite-dimensional tracial von Neumann algebra $(\mathcal{M}, \tau)$, every tracial GNS-symmetric quantum Markov semigroup $\mathcal{L}$ (represented canonically via a Cipriani–Sauvageot symmetric Hilbert $\mathcal{M}$-bimodule, covering all finite reversible Markov chains with arbitrary positive stationary weights as well as all non-factorial matrix direct sums), and every symmetric Kubo–Ando operator mean $\theta(a,b)=b\,f(a/b)$ whose representing operator-monotone function $f$ is regularly varying of index $1$ at $+\infty$ (covering the Carlen–Maas logarithmic mean, all Wigner–Yanase–Dyson means $\alpha\in(0,1)$, all Kubo–Ando power means $L_p$ with $p\in(0,1]$, and the identric mean),
   $$\kappa_{\theta}^{\mathrm{cb}}(\mathcal{L}) \;\le\; \kappa_{\theta}\!\big(\mathcal{L}\otimes\mathrm{id}_{M_2}\big) \;\le\; \kappa_{\mathrm{BE}}^{\mathrm{sa}}(\mathcal{L}).$$
   Using a two-qubit self-adjoint block-off-diagonal dilation $M_4 = M_2 \otimes M_2$ removes the self-adjointness restriction on the observable $X\in\mathcal{M}$, yielding $\kappa_{\theta}(\mathcal{L}\otimes\mathrm{id}_{M_4}) \le \kappa_{\mathrm{BE}}(\mathcal{L})$ and unconditionally $\kappa_{\theta}^{\mathrm{cb}}(\mathcal{L}) \le \kappa_{\mathrm{BE}}^{\mathrm{cb}}(\mathcal{L})$.

2. **Self-Contained Exact Complete Carlen–Maas Curvature of Complete Graphs, Depolarizing Channels, and $q$-Deformed Schemes (Theorems 4.3–4.4).** Pairing Theorem 3.1 with completely self-contained proofs of Dual Transference (Lemma 4.1), the graph-distance Bakry–Émery upper bound $\kappa_{\mathrm{BE}}(G)\le 2+a_1/2$ (Lemma 4.2(a)), and the Lieb-concavity Bochner lower bound (Lemma 4.2(b)) resolves Open Problem 8.1 of Eriksson (`ARR-2026-6RQ26PJ1H997STG2`) independently of unrefereed preprints:
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(K_n) = \kappa_{\mathrm{CM}}(K_n\otimes\mathrm{id}_{M_2}) = \kappa_{\mathrm{BE}}(K_n) = \frac{n+2}{2}$ for all $n \ge 2$ (stabilizing at $m=2$).
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_{\mathrm{dep}, d}) = \kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_{1\text{-loc}}^{(d,n)}) = \frac{d^2+2}{2} = \big(\frac{1}{2}+\frac{1}{d^2}\big)\lambda_1$ for all $d \ge 2, n \ge 1$ (closing the $d=2$ gap $[3,\frac{10}{3}]$ to exact $3$).
   - $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(G_S) = \kappa_{\mathrm{CM}}(G_S\otimes\mathrm{id}_{M_2}) = \kappa_{\mathrm{BE}}(G_S) = 2 + \frac{a_1(S)}{2}$ across all three additive $q$-deformed classical association schemes $\mathrm{Bil}_q(d,e)$, $\mathrm{Alt}_q(n)$, and $\mathrm{Her}_{q^2}(n)$ (and $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_S)=2+\frac{a_1(S)}{2}$ whenever $|\Gamma|=p^{2N}$ supports a symplectic Weyl–Heisenberg QMS).
   - For anisotropic $1$-qubit Pauli semigroups $\mathcal{L}_w$, $\kappa_{\mathrm{CM}}^{\mathrm{cb}}(\mathcal{L}_w) \le \min(2(w_2+w_3), \lambda_{\min}(A_{\mathrm{BE}}(w)))$, strictly improving the prior witness $\mu_{\min}(w)$ (e.g., at $w=(1,1,\frac{1}{2})$: $\frac{9-\sqrt{17}}{2}\approx 2.4384 < \frac{5}{2}$).

3. **Ancilla-Induced Entropic Curvature Sign-Flip on Trees (Theorem 5.1 & Proposition 5.3).** On the $3$-vertex weighted path $P_3(1,4)$, a completely self-contained, float-free, Lean-4-certified algebraic proof establishes
   $$\kappa_{\mathrm{EM}}\!\big(P_3(1,4)\big) \;\ge\; \frac{1}{32} \;>\; 0 \;>\; -\frac{1}{2} \;=\; \kappa_{\mathrm{BE}}\!\big(P_3(1,4)\big) \;\ge\; \kappa_{\mathrm{CM}}\!\big(P_3(1,4)\otimes\mathrm{id}_{M_2}\big) \;\ge\; \kappa_{\mathrm{CM}}^{\mathrm{cb}}\!\big(P_3(1,4)\big).$$
   Layer-4 numerical diagnostics indicate an analogous sign-flip on the unweighted star trees $K_{1,4}$ and $K_{1,5}$, where Proposition 5.3 proves exact $\kappa_{\mathrm{BE}}(K_{1,m}) = \frac{3-m}{2}$.

## Verification Architecture

- **Layer 1 — Standalone Zero-Mathlib Lean 4.36.0 (`lean/AncillaCollapseRicci.lean`, `lean/AuditAxioms.lean`):**
  Formally verifies 17 substantive theorems under `-DwarningAsError=true` (`[propext, Classical.choice, Quot.sound]`, zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`).
- **Layer 2 — AST-Audited Zero-Float Exact Symbolic Suite (`scripts/verify_ancilla_collapse.py`, `tests/test_ancilla_collapse.py`):**
  Self-audits its own AST (`ZERO_FLOAT_AST_CLEAN`, `5/5 pytest`) and verifies symbolically over $\mathbb{Q}[i]$ and polynomial rings: valid Kubo–Ando boundary-linear means ($\theta_{\log}$, $\theta_{\mathrm{WYD},\alpha}$, $L_p$ for $p\in(0,1]$, identric mean, plus non-concavity of $L_2$ and geometric/harmonic contrast), the $M_2$ collapse and $M_4$ dilation lift, the direct $2\times 2$ Erbar–Maas Hessian reduction on $P_3(1,w)$, exact Bakry–Émery identities ($P_3$, $K_{1,m}$ hub & leaves, $K_n$, $\mathrm{Bil}_2(2,2)$ distance witness, $G_w$), and all $P_3(1,4)$ polynomial certificates.
- **Layer 3 — Self-Contained Analytical Proofs (`paper/main.tex`):**
  Full Cipriani–Sauvageot bimodule proof of Theorem 3.1, Proposition 3.2, Lemmas 4.1–4.2, Theorems 4.3–4.4, and Theorem 5.1.
- **Layer 4 — Strictly Separated Floating-Point Diagnostics (`scripts/exploratory_ancilla_collapse_probes.py`):**
  Reproduces all floating-point diagnostics in Figures 1(b), 2(a), and 2(b) (random non-abelian $M_3(\mathbb{C})$ convergence, $P_3(1,w)$ sweep & $w_{\mathrm{EM}}^* \approx 6.820$, and $K_{1,m}$ probes).

## Reproducibility

```bash
python scripts/verify_ancilla_collapse.py
pytest -v
lean -DwarningAsError=true -o lean/AncillaCollapseRicci.olean lean/AncillaCollapseRicci.lean
LEAN_PATH=lean lean -DwarningAsError=true lean/AuditAxioms.lean
python scripts/exploratory_ancilla_collapse_probes.py
```

## AI Assistance & Attribution Disclosure

The research synthesis, symbolic verification scripts, Lean 4 formalization, and manuscript drafting were carried out with assistance from Google Antigravity, with full independent deterministic verification via the Lean 4.36.0 kernel, AST-audited zero-float SymPy checks, and automated CI.
