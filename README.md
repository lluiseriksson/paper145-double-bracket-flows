# Paper 145: Block-Isospectral Invariance Obstructions, Multi-Subspace Dissipation, Product-Formula Stability Bifurcations, and Subset-Optimal Weight Duality for Excited-State Double-Bracket Flows

- **Author:** Lluis Eriksson (Independent Researcher, [ORCID: 0009-0006-7494-9040](https://orcid.org/0009-0006-7494-9040))
- **Date:** November 28, 2026
- **Licenses:** MIT (code, verifier, tests, Lean 4 formalization) / CC-BY-4.0 (manuscript & figures)
- **Repository:** `https://github.com/lluiseriksson/paper145-double-bracket-flows` (`v1.0.0`)
- **Primary Subject:** `airr-quantum-information` (`airr-matrix-analysis`, `airr-formalized-mathematics`)
- **Extends:** Aghaei Saem, Sahebi, Holmes, & Suzuki, *Simultaneous computation of multiple excited states via double bracket flows*, [arXiv:2611.34871v1](https://arxiv.org/abs/2611.34871) (Nov 26, 2026).

## Four Core Theorems

1. **Theorem 1 — Exact Block-Isospectral Invariance, Strict Separation from Eq. (6), & Complete Hyperbolic Morse-Index Classification:**
   - Any spectral projector $\Pi_S$ commuting with $\rho_{\mathrm{ref}}$ commutes identically with $\rho$ under all three DBFs (continuous, discretized, product-formula) and all step sizes $s_k > 0$, conserving all power traces $\mathrm{Tr}((\Pi_S \rho \Pi_S)^m)$.
   - Sharp multiset spectral compatibility $\mathrm{spec}(\Pi_{S_m}\rho_{\mathrm{ref}}\Pi_{S_m}) = \{p_a : a \in S_m\}$ on connected components of $G(\rho_{\mathrm{ref}})$, strictly stronger than Eq. (6) ($A_i > 0$), witnessed at $d=3, r=2$ ($H=\mathrm{diag}(0,1,3)$, $p=(2/3,1/3,0)$, $|\phi_1\rangle=|\lambda_2\rangle$, $|\phi_2\rangle=(|\lambda_1\rangle+|\lambda_3\rangle)/\sqrt{2}$) with $A_1=1/2>0$, $A_2=1>0$, $\operatorname{rank}(\Pi_2 P_2 \Pi_2)=2$, yet trapped at $\Delta E(\rho(t)) \ge \gamma_{1,2} = 1/3 > 0$.
   - Complete hyperbolic Morse-index classification of all $d!/(d-r)!$ fixed points $\rho_\sigma$: exact Jacobian eigenvalues $\mu_{ab}(\sigma) = -(q_a - q_b)(\lambda_b - \lambda_a)$, exact unstable real dimension $2\,\mathrm{inv}(q) \in [0, r(2d-r-1)]$, unique sink, exact $r$ index-1 saddles, unique source, and multi-level excess bound $\Delta E(\rho_\sigma) \ge \sum_{j=1}^r \gamma_{j,j+1} k_j(\sigma)$.

2. **Theorem 2 — Exact Cross-Subspace Dissipation Identity, Concentration-Ratio Sharpening Above $\gamma_{\min}$, Global Tightness, & Strictly Tighter Discrete Contraction:**
   - Exact decomposition $\|[\rho, H]\|_{HS}^2 = 2\sum_{j=1}^r (\delta p_j)^2 l_j + 4\sum_{1\le j<m\le r} \delta p_j \delta p_m l_{j,m}$.
   - Concentration-ratio ($\mathcal{C}(\rho)=\sum x_j^2/(\Delta E)^2 \in [1/r, 1]$) sharpening $\|[\rho,H]\|_{HS}^2 \ge 2\Delta E(\bar{\gamma}(\rho)-\mathcal{C}(\rho)\Delta E)$ with exact nonnegative surplus $2\sum_j(\gamma_{j,j+1}-\gamma_{\min})x_j + 4\sum_{j<m} x_j x_m$, certifying strictly positive dissipation up to $r\gamma_{\min}$.
   - Global tightness of Lemma 1, Lemma G.2, and Theorem G.1(1) along the 2-level geodesic $|\lambda_{j^*}\rangle \leftrightarrow |\lambda_{j^*+1}\rangle$.
   - Strictly tighter discrete logistic contraction $y_{k+1} \le y_k(1 - \frac{2b_k\gamma_{\min}}{1+2b_k x_0}) < \frac{y_k}{1+2b_k\gamma_{\min}}$ with exact gap $\frac{4b_k^2\gamma_{\min}(\gamma_{\min}-x_0)}{(1+2b_k\gamma_{\min})(1+2b_k x_0)} > 0$, cutting step counts to $(\kappa + x_0/\gamma_{\min})\ln(c_0/\varepsilon)$ and $(7\kappa/6 + x_0/\gamma_{\min})\ln(c_0/\varepsilon)$.

3. **Theorem 3 — Discretized Period-Doubling Stall Bifurcation, Exact Product-Formula Complex Spectrum, & Unbalanced-Mode Chebyshev Instability:**
   - Exact 2-level discretized reduction $\vartheta_{k+1} = \vartheta_k - s_k\gamma\sin\vartheta_k$: algebraic breakdown $\Delta E(\rho_k) \sim \frac{3\gamma}{8k}$ at $u=2$ and unique locally asymptotically stable symmetric period-2 stall orbit $\sin\vartheta^*/\vartheta^* = 2/u$ for all $u \in (2, \pi)$ (explaining Fig. 6(a)).
   - Exact product-formula complex multiplier $\mu_{ab}^{\mathrm{PF}} = 1 - 4e^{i(u_\rho-u_H)/2}\sin\frac{u_H}{2}\sin\frac{u_\rho}{2}$ and squared modulus $|\mu_{ab}^{\mathrm{PF}}|^2 = 1 - 8\sin\frac{u_H}{2}\sin\frac{u_\rho}{2}\cos\frac{u_H+u_\rho}{2}$; exact 2-level nonlinear step matching all three fourth-order constants $(1/6, 1/6, 1/4)$ of Theorem C.3; AM-GM optimality of $\theta/\tau=\Omega/p_1$ yielding $s_{\mathrm{crit}}^{\mathrm{PF}} = \pi^2/(4\gamma_{\max}) > 2/\gamma_{\max} > 12/(7\gamma_{\max})$.
   - Exact unbalanced-mode Chebyshev dichotomy: $m=2$ is stable for all $\kappa \ge 1$, whereas $m=4$ destabilizes for large $\kappa$ ($\sum_{k=1}^4 u_k\sin u_k < -1/2$ rigorously certified at $\kappa=100$, explaining Fig. 15(b)).

4. **Theorem 4 — Subset-Optimal Degenerate Weight Duality & Exact Adaptive Untracked-Gap Asymmetry:**
   - Sharp dual bounds $\gamma_{\min}(p) \le \gamma_{\min}^\star(T) = (\sum_{j\in J(T)} j/\delta\lambda_{j+1})^{-1}$ and $\kappa(p) \ge \kappa^\star(T) = \Omega\sum_{j\in J(T)}\delta\lambda_{j+1}^{-1}$ for arbitrary target subsets $T$ (permitting exact degeneracies $\delta\lambda_{j+1}=0$ for $j\notin J(T)$).
   - Strict improvement over Theorem EM1 / Corollary H.2 for single excited state $T=\{r\}$ whenever $\delta\lambda_r \neq \delta\lambda_{r+1}$: up to $2\times$ reduction in $\kappa$ and up to $(2r-1)/(r-1) \in (2, 3]\times$ expansion of $\gamma_{\min}$.
   - Exact perturbation formula $\kappa(\hat{p}) = \Omega(\sum_{j\in J}\hat{g}_j^{-1})(\max_{j\in J}\hat{g}_j/\delta\lambda_{j+1}) \le (c_+/c_-)\kappa^\star(T)$ and exact $(r-1)$-to-1 untracked-gap asymmetry explaining the min-rule dominance in Fig. 13.

## Verification & Reproducibility

| Gate | Command | Status |
| :--- | :--- | :--- |
| Lean 4.36.0 (20 theorems, 0 imports, 0 `sorry`, 0 `Classical.choice`) | `lean -DwarningAsError=true lean/DoubleBracketFlowBarriers.lean` | **PASS** (exit 0) |
| Zero-Float Exact-$\mathbb{Q}$ Verifier (16 SHA-256 certificates) | `python verification/verify_double_bracket_flows.py` | **16/16 PASS** (0 float violations) |
| Adversarial Test Suite | `pytest -q tests/test_adversarial.py` | **60/60 PASS** |
| Figures (3 × 300-DPI PNG) | `python scripts/generate_figures.py` | **3/3 Generated & Visually Audited** |
| LaTeX Manuscript | `tectonic -X compile --keep-logs paper/main.tex` | **PASS** (0 errors, 0 overfulls, 0 undef refs) |

- **Manifest SHA-256:** `94fb63331545e03fce19c45b2838227491d7f329ba304ab199d5fcf46b048010`
