#!/usr/bin/env python3
"""
Generate 3 publication-grade 300-DPI figures for Paper 145.
Outputs:
  paper/figures/fig1_invariance_and_dissipation.png
  paper/figures/fig2_bifurcation_and_pf_stability.png
  paper/figures/fig3_weight_duality_and_asymmetry.png
"""

from __future__ import annotations

import pathlib
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from scipy.linalg import expm

OUT_DIR = pathlib.Path(__file__).resolve().parent.parent / "paper" / "figures"
OUT_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update(
    {
        "font.family": "serif",
        "font.size": 10.5,
        "axes.titlesize": 11.5,
        "axes.labelsize": 10.5,
        "legend.fontsize": 9.0,
        "xtick.labelsize": 9.5,
        "ytick.labelsize": 9.5,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "axes.grid": True,
        "grid.alpha": 0.25,
        "grid.linestyle": "--",
        "figure.dpi": 300,
    }
)

# Colorblind-safe Okabe-Ito palette
C_BLUE = "#0072B2"
C_ORANGE = "#D55E00"
C_GREEN = "#009E73"
C_PURPLE = "#CC79A7"
C_GOLD = "#E69F00"
C_DARK = "#222222"


def make_fig1() -> None:
    """Fig 1: (a) Block-isospectral trapping witness; (b) Concentration-ratio dissipation sharpening."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.5), constrained_layout=True)

    # --- Panel (a): Exact d=3, r=2 separation witness dynamics ---
    H = np.diag([0.0, 1.0, 3.0])
    p = np.array([2.0 / 3.0, 1.0 / 3.0, 0.0])
    E_star = float(np.sum(p * np.diag(H)))  # 1/3
    gmin = 1.0 / 3.0
    gmax = (2.0 / 3.0) * 3.0  # 2.0
    Omega = 3.0
    p1 = 2.0 / 3.0

    phi1 = np.array([0.0, 1.0, 0.0])
    phi2 = np.array([1.0, 0.0, 1.0]) / np.sqrt(2.0)
    rho0 = p[0] * np.outer(phi1, phi1) + p[1] * np.outer(phi2, phi2)

    # Perturbed state with tiny cross-block rotation eps = 0.02 mixing |phi1> and |phi2>
    eps = 0.02
    c_e, s_e = np.cos(eps), np.sin(eps)
    K = np.array([[0.0, -1.0, 0.0], [1.0, 0.0, 0.0], [0.0, 0.0, 0.0]])
    U_pert = expm(eps * K)
    rho0_pert = U_pert @ rho0 @ U_pert.T

    # Simulate discretized & product-formula DBF (step s = 0.25) and continuous-time (RK4)
    s_step = 0.25
    n_steps = 90
    ts = np.arange(n_steps + 1) * s_step

    def sim_disc(rho_init: np.ndarray) -> np.ndarray:
        rho = rho_init.copy()
        vals = [(np.trace(rho @ H).real - E_star) / gmin]
        for _ in range(n_steps):
            W = rho @ H - H @ rho
            V = expm(s_step * W)
            rho = V @ rho @ V.conj().T
            vals.append((np.trace(rho @ H).real - E_star) / gmin)
        return np.array(vals)

    def sim_pf(rho_init: np.ndarray) -> np.ndarray:
        rho = rho_init.copy()
        tau = np.sqrt(s_step * p1 / Omega)
        theta = np.sqrt(s_step * Omega / p1)
        U_H = expm(1j * tau * H)
        U_Hm = U_H.conj().T
        vals = [(np.trace(rho @ H).real - E_star) / gmin]
        for _ in range(n_steps):
            U_r = expm(1j * theta * rho)
            V = U_H @ U_r @ U_Hm @ U_r.conj().T
            rho = V @ rho @ V.conj().T
            vals.append((np.trace(rho @ H).real - E_star) / gmin)
        return np.array(vals)

    def sim_cont(rho_init: np.ndarray) -> np.ndarray:
        rho = rho_init.copy()
        sub = 10
        dt = s_step / sub
        vals = [(np.trace(rho @ H).real - E_star) / gmin]

        def rhs(r: np.ndarray) -> np.ndarray:
            W = r @ H - H @ r
            return W @ r - r @ W

        for _ in range(n_steps):
            for _ in range(sub):
                k1 = rhs(rho)
                k2 = rhs(rho + 0.5 * dt * k1)
                k3 = rhs(rho + 0.5 * dt * k2)
                k4 = rhs(rho + dt * k3)
                rho = rho + (dt / 6.0) * (k1 + 2 * k2 + 2 * k3 + k4)
            vals.append((np.trace(rho @ H).real - E_star) / gmin)
        return np.array(vals)

    y_cont = sim_cont(rho0)
    y_disc = sim_disc(rho0)
    y_pf = sim_pf(rho0)
    y_pert = sim_disc(rho0_pert)

    ax1.semilogy(ts, y_cont, color=C_BLUE, lw=2.3, label=r"Continuous DBF (trapped, $\epsilon=0$)")
    ax1.semilogy(ts, y_disc, color=C_ORANGE, lw=1.9, ls="--", label=r"Discretized DBF (trapped, $\epsilon=0$)")
    ax1.semilogy(ts, y_pf, color=C_GOLD, lw=1.9, ls=":", label=r"Product-formula DBF (trapped, $\epsilon=0$)")
    ax1.semilogy(ts, y_pert, color=C_GREEN, lw=2.2, label=r"Cross-block perturbation ($\epsilon=0.02$)")
    ax1.axhline(1.0, color=C_DARK, lw=1.1, ls="-.", alpha=0.75)
    ax1.annotate(
        r"Exact block floor $\Delta E = \gamma_{1,2} = \frac{1}{3}$",
        xy=(14.5, 1.0),
        xytext=(6.2, 1.85),
        fontsize=9.0,
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9),
    )
    ax1.set_xlabel(r"Flow time $t = k s$")
    ax1.set_ylabel(r"Normalized energy excess $\Delta E(\rho) / \gamma_{\min}$")
    ax1.set_title(r"(a) Block-Isospectral Trapping Despite $A_1=\frac{1}{2}, A_2=1$")
    ax1.set_xlim(0, ts[-1])
    ax1.set_ylim(2e-4, 5.0)
    ax1.legend(loc="lower left", frameon=True, framealpha=0.92)

    # --- Panel (b): Concentration-ratio sharpening above gamma_min ---
    x_grid = np.linspace(0.0, 4.1, 500)
    y_lem1 = x_grid * (1.0 - x_grid)
    y_r2 = x_grid * (1.0 - 0.5 * x_grid)
    y_r3 = x_grid * (1.0 - (1.0 / 3.0) * x_grid)
    y_r4 = x_grid * (1.0 - 0.25 * x_grid)

    ax2.axhline(0.0, color=C_DARK, lw=1.0)
    ax2.axvline(1.0, color=C_DARK, lw=1.0, ls=":")
    ax2.plot(x_grid, y_lem1, color=C_ORANGE, lw=2.2, ls="--", label=r"Lemma 1 ($\mathcal{C}=1$, vacuous $> \gamma_{\min}$)")
    ax2.plot(x_grid, y_r2, color=C_GOLD, lw=2.0, label=r"Theorem 2 ($\mathcal{C}=1/2,\; r=2$)")
    ax2.plot(x_grid, y_r3, color=C_BLUE, lw=2.2, label=r"Theorem 2 ($\mathcal{C}=1/3,\; r=3$)")
    ax2.plot(x_grid, y_r4, color=C_GREEN, lw=2.2, label=r"Theorem 2 ($\mathcal{C}=1/4,\; r=4$)")

    # Plot exact C06 d=6, r=3 witness
    # From C06: gamma_min = 5/3, DeltaE/gamma_min ~ 1.9464, sharp_lb/(2*gamma_min^2)
    dE_ratio = 1.9464
    # Exact C06 values:
    xs_c06 = np.array([750 / 169, 750 / 169 + 294 / 125, 750 / 169 + 294 / 125 + 2430 / 1681]) / 6.0
    gmin_c06 = 5.0 / 3.0
    dE_c06 = np.sum(xs_c06)
    sharp_c06 = np.sum(xs_c06 * (gmin_c06 - xs_c06)) / (gmin_c06 ** 2)
    lem1_c06 = (dE_c06 / gmin_c06) * (1.0 - dE_c06 / gmin_c06)

    ax2.scatter([dE_c06 / gmin_c06], [sharp_c06], color=C_PURPLE, s=70, zorder=6, edgecolor=C_DARK, label=r"Cert. C06 ($d=6,r=3$ witness)")
    ax2.scatter([dE_c06 / gmin_c06], [lem1_c06], color=C_ORANGE, marker="x", s=65, lw=2.0, zorder=6)
    ax2.annotate(
        r"C06: $\Delta E \approx 1.95\,\gamma_{\min}$" + "\n" + r"(Lemma 1 $<0$, Thm 2 $>0$)",
        xy=(dE_c06 / gmin_c06, sharp_c06),
        xytext=(2.18, 1.05),
        fontsize=8.6,
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9),
    )

    ax2.set_xlabel(r"Normalized energy excess $\Delta E(\rho) / \gamma_{\min}$")
    ax2.set_ylabel(r"Certified lower bound on $\|[\rho,H]\|_{\mathrm{HS}}^2 / (2\gamma_{\min}^2)$")
    ax2.set_title(r"(b) Multi-Subspace Dissipation Certification up to $r\gamma_{\min}$")
    ax2.set_xlim(0.0, 4.1)
    ax2.set_ylim(-1.2, 1.55)
    ax2.legend(loc="lower left", frameon=True, framealpha=0.92, fontsize=8.4)

    fig.savefig(OUT_DIR / "fig1_invariance_and_dissipation.png", dpi=300)
    plt.close(fig)


def make_fig2() -> None:
    """Fig 2: (a) Discretized period-2 stall bifurcation & PF linear threshold; (b) Chebyshev unbalanced instability."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.5), constrained_layout=True)

    # --- Panel (a): Discretized period-doubling bifurcation & PF stability threshold ---
    # Solve sin(theta)/theta = 2/u for u in (2, 3.6)
    th_vals = np.linspace(1e-4, 2.05, 800)
    u_branch = 2.0 * th_vals / np.sin(th_vals)
    stable_mask = th_vals < 0.5 * np.pi
    unstable_mask = th_vals >= 0.5 * np.pi

    ax1.axvspan(2.0, np.pi, color=C_ORANGE, alpha=0.10, label=r"Stable period-2 stall window $u\in(2,\pi)$")
    ax1.plot([0.0, 2.0], [0.0, 0.0], color=C_BLUE, lw=2.5, label=r"Stable target $\vartheta=0$ ($u<2$)")
    ax1.plot([2.0, 3.6], [0.0, 0.0], color=C_BLUE, lw=1.6, ls=":", label=r"Unstable $\vartheta=0$ ($u>2$)")
    ax1.plot(u_branch[stable_mask], th_vals[stable_mask], color=C_ORANGE, lw=2.4, label=r"Stable period-2 orbit $\pm\vartheta^*(u)$")
    ax1.plot(u_branch[stable_mask], -th_vals[stable_mask], color=C_ORANGE, lw=2.4)
    ax1.plot(u_branch[unstable_mask], th_vals[unstable_mask], color=C_ORANGE, lw=1.8, ls="--", label=r"Unstable period-2 ($u>\pi$)")
    ax1.plot(u_branch[unstable_mask], -th_vals[unstable_mask], color=C_ORANGE, lw=1.8, ls="--")

    # Vertical threshold markers: 12/7, 2, pi^2/4, pi
    thresholds = [
        (12.0 / 7.0, r"$\frac{12}{7}$ (Thm C.3)", C_GREEN, -1.78, -0.39),
        (2.0, r"$2$ (Disc.)", C_DARK, -1.78, 0.03),
        (np.pi ** 2 / 4.0, r"$\frac{\pi^2}{4}$ (PF crit.)", C_PURPLE, 1.52, 0.05),
        (np.pi, r"$\pi$ (P2 edge)", C_ORANGE, 1.80, -0.34),
    ]
    for x0, lbl, col, ytxt, dx in thresholds:
        ax1.axvline(x0, color=col, lw=1.3, ls="-.", alpha=0.85)
        ax1.text(x0 + dx, ytxt, lbl, color=col, fontsize=8.3, fontweight="bold")

    ax1.set_xlabel(r"Dimensionless step size $u = s \gamma_{\max}$")
    ax1.set_ylabel(r"Bloch angle $\vartheta$ (rad)")
    ax1.set_title(r"(a) Discretized Stall Bifurcation & PF Threshold Hierarchy")
    ax1.set_xlim(1.3, 3.60)
    ax1.set_ylim(-1.98, 2.02)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.0)

    # --- Panel (b): Unbalanced-mode Chebyshev stability sum S_m(kappa) ---
    kappas = np.geomspace(1.0, 400.0, 500)

    def cheb_sum(m: int, k_arr: np.ndarray) -> np.ndarray:
        out = np.zeros_like(k_arr)
        for j in range(1, m + 1):
            cj = np.cos((2 * j - 1) * np.pi / (2 * m))
            inv_s = 0.5 * (1.0 + 1.0 / k_arr) + 0.5 * (1.0 - 1.0 / k_arr) * cj
            uj = 1.0 / np.sqrt(inv_s)
            out += uj * np.sin(uj)
        return out

    S2 = cheb_sum(2, kappas)
    S4 = cheb_sum(4, kappas)
    S4_100 = float(cheb_sum(4, np.array([100.0]))[0])

    ax2.axhline(0.0, color=C_DARK, lw=1.1)
    ax2.axhspan(-1.8, 0.0, color=C_ORANGE, alpha=0.09)
    ax2.semilogx(kappas, S2, color=C_BLUE, lw=2.4, label=r"$m=2$: $S_2(\kappa) > 0\;\forall\,\kappa \geq 1$ (stable)")
    ax2.semilogx(kappas, S4, color=C_ORANGE, lw=2.4, label=r"$m=4$: destabilizes for $\kappa > 52$")
    ax2.scatter([100.0], [S4_100], color=C_PURPLE, s=75, zorder=6, edgecolor=C_DARK, label=r"Cert. C12 ($\kappa=100$, $S_4 < -\frac{1}{2}$)")
    ax2.annotate(
        rf"$S_4(100) = {S4_100:.3f} < -\frac{{1}}{{2}}$" + "\n(unbalanced mode amplified)",
        xy=(100.0, S4_100),
        xytext=(5.5, -1.55),
        fontsize=8.6,
        arrowprops=dict(arrowstyle="->", color=C_DARK, lw=0.9),
    )
    ax2.text(1.3, -0.42, "Unstable zone ($S_m < 0$)", color=C_ORANGE, fontsize=8.8, style="italic")

    ax2.set_xlabel(r"Condition number $\kappa = \gamma_{\max} / \gamma_{\min}$")
    ax2.set_ylabel(r"Chebyshev stability sum $S_m(\kappa) = \sum_{k=1}^m u_k \sin u_k$")
    ax2.set_title(r"(b) Unbalanced-Mode Chebyshev Instability ($m=2$ vs. $m=4$)")
    ax2.set_xlim(1.0, 400.0)
    ax2.set_ylim(-1.85, 5.65)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.92, fontsize=8.4)

    fig.savefig(OUT_DIR / "fig2_bifurcation_and_pf_stability.png", dpi=300)
    plt.close(fig)


def make_fig3() -> None:
    """Fig 3: (a) Strict EM1 improvement for T={r}; (b) Adaptive untracked-gap asymmetry (Fig. 13)."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.8, 4.5), constrained_layout=True)

    # --- Panel (a): Single excited state improvement over Theorem EM1 ---
    rho_gap = np.geomspace(1.0, 60.0, 400)  # g_+ / g_- >= 1
    kappa_gain = 2.0 * rho_gap / (1.0 + rho_gap)
    gamma_r2 = 3.0 * rho_gap / (1.0 * rho_gap + 2.0)
    gamma_r3 = 5.0 * rho_gap / (2.0 * rho_gap + 3.0)
    gamma_r10 = 19.0 * rho_gap / (9.0 * rho_gap + 10.0)

    ax1.semilogx(rho_gap, gamma_r2, color=C_BLUE, lw=2.3, label=r"$\gamma_{\min}^\star / \gamma_{\min}^{\mathrm{EM1}}$ ($r=2 \to 3\times$)")
    ax1.semilogx(rho_gap, gamma_r3, color=C_GREEN, lw=2.1, label=r"$\gamma_{\min}^\star / \gamma_{\min}^{\mathrm{EM1}}$ ($r=3 \to 2.5\times$)")
    ax1.semilogx(rho_gap, gamma_r10, color=C_GOLD, lw=2.0, ls="-.", label=r"$\gamma_{\min}^\star / \gamma_{\min}^{\mathrm{EM1}}$ ($r=10 \to 2.11\times$)")
    ax1.semilogx(rho_gap, kappa_gain, color=C_ORANGE, lw=2.3, ls="--", label=r"$\kappa^{\mathrm{EM1}} / \kappa^\star(\{r\})$ (all $r \to 2\times$)")
    ax1.axhline(2.0, color=C_DARK, lw=0.9, ls=":")
    ax1.axhline(3.0, color=C_DARK, lw=0.9, ls=":")
    ax1.text(1.15, 3.04, r"Exact $r=2$ supremum: $3\times$", fontsize=8.4, color=C_DARK)
    ax1.text(1.15, 2.04, r"Asymptotic $\kappa$ speedup: $2\times$", fontsize=8.4, color=C_DARK)

    ax1.set_xlabel(r"Adjacent gap asymmetry ratio $g_+ / g_- = \delta\lambda_{r+1} / \delta\lambda_r$")
    ax1.set_ylabel(r"Exact improvement factor over Theorem EM1")
    ax1.set_title(r"(a) Subset-Optimal Improvement Over Theorem EM1 ($T=\{r\}$)")
    ax1.set_xlim(1.0, 60.0)
    ax1.set_ylim(0.95, 3.25)
    ax1.legend(loc="lower right", frameon=True, framealpha=0.92, fontsize=8.3)

    # --- Panel (b): Exact untracked-gap asymmetry (Fig. 13 TFIM model) ---
    # Exact C16 / Lean thm20 TFIM regime: S_9 = 640, s_10 = 10000/126 = 79.365
    S9 = 640.0
    s10 = 10000.0 / 126.0
    k_star = 2.0 * (S9 + s10)

    alphas = np.geomspace(1.0 / 5.0, 5.0, 600)
    k_ratio = np.where(
        alphas >= 1.0,
        (alphas * S9 + s10) / (S9 + s10),
        (S9 + (1.0 / alphas) * s10) / (S9 + s10),
    )

    ax2.semilogx(alphas, k_ratio, color=C_BLUE, lw=2.5, label=r"Exact $\kappa(\hat{p}) / \kappa^\star$ ($r=10$ TFIM)")
    ax2.axvline(1.0, color=C_DARK, lw=1.1, ls=":")
    ax2.axvspan(1.0 / 5.0, 1.0, color=C_GREEN, alpha=0.07)
    ax2.axvspan(1.0, 5.0, color=C_ORANGE, alpha=0.08)

    # Mark alpha = 1/3 (min rule) vs alpha = 3 (symmetric 3x overestimation)
    r_under3 = (S9 + 3.0 * s10) / (S9 + s10)
    r_over3 = (3.0 * S9 + s10) / (S9 + s10)
    ax2.scatter([1.0 / 3.0], [r_under3], color=C_GREEN, s=80, zorder=6, edgecolor=C_DARK, label=rf"Min rule ($\alpha=1/3$): ${r_under3:.3f}\times$ ($+22.1\%$)")
    ax2.scatter([3.0], [r_over3], color=C_ORANGE, s=80, zorder=6, edgecolor=C_DARK, label=rf"$3\times$ overest. ($\alpha=3$): ${r_over3:.3f}\times$ ($+177.9\%$)")

    ax2.annotate(
        r"Single-term penalty" + "\n" + r"$(\alpha^{-1}-1)\Omega/\delta\lambda_{r+1}$",
        xy=(1.0 / 3.0, r_under3),
        xytext=(0.22, 2.35),
        fontsize=8.5,
        color=C_GREEN,
        arrowprops=dict(arrowstyle="->", color=C_GREEN, lw=1.0),
    )
    ax2.annotate(
        r"$(r-1)$-term global penalty" + "\n" + r"$(\alpha-1)\Omega\sum_{j=1}^{r-1}\delta\lambda_{j+1}^{-1}$",
        xy=(3.0, r_over3),
        xytext=(1.22, 3.65),
        fontsize=8.5,
        color=C_ORANGE,
        arrowprops=dict(arrowstyle="->", color=C_ORANGE, lw=1.0),
    )

    ax2.set_xlabel(r"Untracked-gap estimate ratio $\alpha = \hat{g}_r / \delta\lambda_{r+1}$")
    ax2.set_ylabel(r"Condition number inflation $\kappa(\hat{p}) / \kappa^\star$")
    ax2.set_title(r"(b) Exact Adaptive Untracked-Gap Asymmetry ($r=10$)")
    ax2.set_xlim(1.0 / 5.0, 5.0)
    ax2.set_ylim(0.85, 4.75)
    ax2.set_xticks([0.2, 1.0 / 3.0, 0.5, 1.0, 2.0, 3.0, 5.0])
    ax2.set_xticklabels([r"$1/5$", r"$1/3$", r"$1/2$", r"$1$", r"$2$", r"$3$", r"$5$"])
    ax2.xaxis.set_minor_formatter(plt.NullFormatter())
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92, fontsize=8.2)

    fig.savefig(OUT_DIR / "fig3_weight_duality_and_asymmetry.png", dpi=300)
    plt.close(fig)


def main() -> None:
    make_fig1()
    make_fig2()
    make_fig3()
    print("Generated 3 figures in", OUT_DIR)


if __name__ == "__main__":
    main()
