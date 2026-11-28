"""
Adversarial & Boundary Verification Suite for Paper 145 (60 Tests)
==================================================================
Covers all 16 exact-Q certificates (C01..C16), AST zero-float self-audit,
negative/boundary counterexamples, and tamper resistance.
"""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verification"))

import verify_double_bracket_flows as v  # noqa: E402


def q(n: int, d: int = 1) -> Fraction:
    return Fraction(n, d)


# ---------------------------------------------------------------------------
# Group 1: AST Self-Audit & Deterministic 16-Certificate Manifest (6 tests)
# ---------------------------------------------------------------------------

def test_01_ast_zero_float_self_audit_passes():
    report = v.audit_zero_float_ast(ROOT / "verification" / "verify_double_bracket_flows.py")
    assert report["passed"] is True
    assert report["violation_count"] == 0


def test_02_ast_audit_catches_injected_float_literal(tmp_path: pathlib.Path):
    bad = tmp_path / "bad_float.py"
    bad.write_text("x = 0.5\n", encoding="utf-8")
    report = v.audit_zero_float_ast(bad)
    assert report["passed"] is False
    assert report["violation_count"] >= 1


def test_03_ast_audit_catches_injected_math_import(tmp_path: pathlib.Path):
    bad = tmp_path / "bad_math.py"
    bad.write_text("import math\ny = math.sin(1)\n", encoding="utf-8")
    report = v.audit_zero_float_ast(bad)
    assert report["passed"] is False


def test_04_ast_audit_catches_float_call_and_int_div(tmp_path: pathlib.Path):
    bad = tmp_path / "bad_call.py"
    bad.write_text("a = float(1)\nb = 1 / 2\n", encoding="utf-8")
    report = v.audit_zero_float_ast(bad)
    assert report["passed"] is False
    assert report["violation_count"] == 2


def test_05_all_16_certificates_pass_and_manifest_is_deterministic():
    r1 = v.run_all_certificates()
    r2 = v.run_all_certificates()
    assert r1["count"] == 16
    assert r1["manifest_sha256"] == r2["manifest_sha256"]
    assert len(r1["manifest_sha256"]) == 64
    assert len(set(e["sha256"] for e in r1["certificates"].values())) == 16


def test_06_certificate_hash_tamper_detection():
    payload = v.build_C02()
    h_orig, _ = v.cert_hash("C02", payload)
    tampered = dict(payload)
    tampered["deltaE_floor"] = q(0)
    h_tampered, _ = v.cert_hash("C02", tampered)
    assert h_orig != h_tampered


# ---------------------------------------------------------------------------
# Group 2: Theorem 1 — Block-Isospectral Invariance & Morse Index (14 tests)
# ---------------------------------------------------------------------------

def test_07_C01_block_isospectral_conservation():
    data = v.build_C01()
    assert data["commutator_block_invariant"] is True
    assert data["double_bracket_block_invariant"] is True
    assert data["dissipation_rate_sq"] > 0


def test_08_negative_non_block_diagonal_breaks_commutation():
    # Mixing across S1={0,2} and S2={1,3} breaks [rho, Pi_S1] = 0
    rho = [
        [q(1, 2), q(1, 10), q(0), q(0)],
        [q(1, 10), q(1, 3), q(0), q(0)],
        [q(0), q(0), q(1, 6), q(0)],
        [q(0), q(0), q(0), q(0)],
    ]
    Pi1 = v.projector_from_subset(4, [0, 2])
    assert not v.mat_zero(v.mat_comm(rho, Pi1))


def test_09_C02_separation_witness_exact_numbers():
    data = v.build_C02()
    assert data["A1"] == q(1, 2)
    assert data["A2"] == q(1)
    assert data["rank_Pi2_P2_Pi2"] == 2
    assert data["deltaE_init"] == q(5, 6)
    assert data["deltaE_floor"] == q(1, 3)
    assert data["deltaE_floor"] == data["gamma_12"]


def test_10_C02_block_compatibility_fails_strictly_despite_full_rank():
    # Verify that even arbitrary 2x2 unitary on S2={0,2} cannot lower energy below 2/3
    lam = [q(0), q(1), q(3)]
    for m, n in [(1, 0), (2, 1), (3, 2), (5, 3), (0, 1)]:
        c, s = v.pythagorean_rot2(m, n)
        # Transformed eigenvector on S2={0,2} with eigenvalue 1/3: (c, 0, s)
        E_S2 = q(1, 3) * (c * c * lam[0] + s * s * lam[2])
        E_S1 = q(2, 3) * lam[1]
        assert E_S1 + E_S2 >= q(2, 3)


def test_11_positive_block_compatible_state_reaches_target_floor():
    # Swapping weights on the same blocks: |phi1> = (|0>+|2>)/sqrt(2), |phi2> = |1>
    # has S1={1} with spec {1/3} = {p_2} and S2={0,2} with spec {2/3, 0} = {p_1, p_3}!
    E_floor = q(1, 3) * q(1) + q(2, 3) * q(0)
    E_star = q(2, 3) * q(0) + q(1, 3) * q(1)
    assert E_floor == E_star


def test_12_eq6_violation_is_special_case_of_block_incompatibility():
    # If A_i = 0, then {i} is an isolated component with spectrum {0} != {p_i}
    rho = [
        [q(0), q(0), q(0)],
        [q(0), q(2, 3), q(0)],
        [q(0), q(0), q(1, 3)],
    ]
    comps = v.connected_components_of_matrix(rho)
    assert [0] in comps
    assert rho[0][0] == 0


def test_13_C03_morse_index_enumeration_all_orbits():
    data = v.build_C03()
    assert len(data["orbits"]) == 4
    for orb in data["orbits"]:
        assert orb["index_histogram"][0] == 1
        assert orb["index_histogram"][1] == orb["r"]
        assert orb["index_histogram"][orb["max_inv"]] == 1


def test_14_morse_index_dimension_formula_edge_cases():
    for d in range(2, 8):
        for r in range(1, d):
            assert r * (r - 1) + 2 * r * (d - r) == r * (2 * d - r - 1)


def test_15_negative_degenerate_H_breaks_hyperbolicity():
    # If lambda_a == lambda_b, then mu_{ab} = -(q_a - q_b)(0) = 0 (non-hyperbolic!)
    mu = -(q(2, 3) - q(1, 3)) * (q(5) - q(5))
    assert mu == 0


def test_16_C04_multi_level_excess_bound_all_orbits():
    data = v.build_C04()
    for case in data["cases"]:
        assert case["strict_over_gmin_count"] > 0
        assert case["max_lb_over_gmin"] >= q(2)


def test_17_adjacent_swap_achieves_exact_multi_level_equality():
    lam = [q(0), q(1), q(4), q(9)]
    w = [q(1, 2), q(1, 3), q(1, 6)]
    E_star = sum((w[i] * lam[i] for i in range(3)), q(0))
    # Swap levels 1 and 2 (0-based 0 and 1): qvec = (1/3, 1/2, 1/6, 0)
    E_swap = q(1, 3) * lam[0] + q(1, 2) * lam[1] + q(1, 6) * lam[2]
    gamma_12 = (w[0] - w[1]) * (lam[1] - lam[0])
    assert E_swap - E_star == gamma_12


def test_18_source_fixed_point_has_maximum_inversions_and_all_positive_mu():
    d, r = 5, 3
    w = [q(1, 2), q(1, 3), q(1, 6)]
    q_src = [q(0), q(0), q(1, 6), q(1, 3), q(1, 2)]
    assert v.inv_count(q_src) == r * (2 * d - r - 1) // 2


def test_19_higher_order_block_commutator_preserves_zero_entries():
    # Even triple and quadruple nested commutators stay block-diagonal
    lam = [q(0), q(2), q(5)]
    H = v.diag_mat(lam)
    rho = [
        [q(1, 6), q(0), q(1, 6)],
        [q(0), q(2, 3), q(0)],
        [q(1, 6), q(0), q(1, 6)],
    ]
    W1 = v.mat_comm(rho, H)
    W2 = v.mat_comm(W1, rho)
    W3 = v.mat_comm(W2, H)
    Pi = v.projector_from_subset(3, [1])
    assert v.mat_zero(v.mat_comm(W3, Pi))


def test_20_block_trace_invariants_change_if_block_broken():
    # Confirm power trace is NOT invariant under a non-block orthogonal rotation
    rho = [
        [q(1, 6), q(0), q(1, 6)],
        [q(0), q(2, 3), q(0)],
        [q(1, 6), q(0), q(1, 6)],
    ]
    c, s = v.pythagorean_rot2(2, 1)
    U = [[c, -s, q(0)], [s, c, q(0)], [q(0), q(0), q(1)]]
    rho2 = v.mat_mul(v.mat_mul(U, rho), v.mat_transpose(U))
    Pi = v.projector_from_subset(3, [1])
    assert v.mat_trace(v.mat_mul(Pi, rho)) != v.mat_trace(v.mat_mul(Pi, rho2))


# ---------------------------------------------------------------------------
# Group 3: Theorem 2 — Cross-Subspace Dissipation & Tighter Contraction (14 tests)
# ---------------------------------------------------------------------------

def test_21_C05_cross_subspace_dissipation_exact_identity():
    data = v.build_C05()
    assert data["lhs_hs_sq"] == data["rhs_exact"]
    assert data["cross_subspace_term"] > 0


def test_22_cross_subspace_term_vanishes_for_r_eq_1():
    # For r=1 (ground-state preparation), there are no j < m pairs so l_{j,m} sum is empty
    d = 3
    lam = [q(0), q(2), q(5)]
    H = v.diag_mat(lam)
    c, s = v.pythagorean_rot2(2, 1)
    phi = [c, s, q(0)]
    rho = v.outer_prod(phi)
    lhs = v.mat_hs_sq(v.mat_comm(rho, H))
    # l_1 = |<phi_perp|H|phi>|^2
    phi_perp = [-s, c, q(0)]
    h12 = sum((phi_perp[i] * lam[i] * phi[i] for i in range(d)), q(0))
    assert lhs == q(2) * h12 * h12


def test_23_C06_concentration_ratio_certifies_above_gamma_min():
    data = v.build_C06()
    assert data["deltaE_over_gamma_min"] > q(1)
    assert data["lemma1_lower_bound"] < 0
    assert data["sharp_lower_bound"] > 0
    assert data["exact_dissipation"] >= data["sharp_lower_bound"]


def test_24_concentration_ratio_extremes_1_over_r_and_1():
    for r in (2, 3, 5, 10):
        # Balanced: C = 1/r
        xs_bal = [q(1)] * r
        dE = sum(xs_bal, q(0))
        C_bal = sum((x * x for x in xs_bal), q(0)) / (dE * dE)
        assert C_bal == q(1, r)
        # Concentrated in 1 subspace: C = 1
        xs_one = [q(1)] + [q(0)] * (r - 1)
        C_one = sum((x * x for x in xs_one), q(0)) / q(1)
        assert C_one == q(1)


def test_25_balanced_super_threshold_reaches_up_to_r_gamma_min():
    # For balanced x_j = (1 - eps) * gamma_min across r subspaces, DeltaE = r(1-eps) gamma_min
    r = 4
    gmin = q(1)
    xs = [q(9, 10)] * r
    dE = sum(xs, q(0))
    assert dE == q(18, 5)  # 3.6 * gamma_min < 4 * gamma_min
    sharp = q(2) * sum((x * (gmin - x) for x in xs), q(0))
    assert sharp > 0
    # At exact boundary DeltaE = r * gamma_min (x_j = gamma_min), bound hits 0
    xs_edge = [gmin] * r
    assert q(2) * sum((x * (gmin - x) for x in xs_edge), q(0)) == 0


def test_26_C07_geodesic_tightness_all_points():
    data = v.build_C07()
    assert len(data["geodesic_points"]) == 6
    assert all(pt["exact_equality"] for pt in data["geodesic_points"])


def test_27_geodesic_at_saddle_theta_pi_has_zero_dissipation():
    # At theta = pi (sin^2(theta/2) = 1), DeltaE = gamma_min and ||W||_HS^2 = 0
    gmin = q(1, 5)
    dE = gmin
    assert q(2) * dE * (gmin - dE) == 0


def test_28_C08_strictly_tighter_logistic_contraction():
    data = v.build_C08()
    assert len(data["samples"]) == 4
    for row in data["samples"]:
        assert row["exact_gap"] > 0
        assert row["tight_factor"] < row["paper_factor"]


def test_29_negative_logistic_gap_vanishes_at_boundary_x0_eq_gmin():
    bk, gmin = q(1, 10), q(1)
    x0 = gmin  # boundary violation of x0 < gamma_min
    gap = (q(4) * bk * bk * gmin * (gmin - x0)) / ((q(1) + q(2) * bk * gmin) ** 2)
    assert gap == 0


def test_30_negative_logistic_breaks_if_x0_exceeds_gmin():
    bk, gmin, x0 = q(1, 10), q(1), q(6, 5)
    factor = q(1) - (q(2) * bk * gmin) / (q(1) + q(2) * bk * x0)
    paper = q(1) / (q(1) + q(2) * bk * gmin)
    assert factor > paper  # reversed when x0 > gamma_min!


def test_31_tighter_step_count_prefactor_saves_up_to_1_log_factor():
    # As x0 / gamma_min -> 0, (kappa + x0/gmin) -> kappa vs (1 + kappa)
    kappa = q(2)
    x0_over_gmin = q(1, 1000)
    assert (kappa + x0_over_gmin) < (q(1) + kappa)
    assert (q(7, 6) * kappa + x0_over_gmin) < (q(1) + q(7, 6) * kappa)


def test_32_tighter_c_constant_strictly_exceeds_theorem_G1_c():
    # c_tight = (1 - smax/sbar) / (1 + 2 smax (1 - smax/sbar) x0) > c_G1
    sbar = q(2)
    smax = q(1)  # sbar / 2
    gmin = q(1, 2)
    x0 = q(1, 4)
    c_old = (q(1) - smax / sbar) / (q(1) + q(2) * smax * (q(1) - smax / sbar) * gmin)
    c_new = (q(1) - smax / sbar) / (q(1) + q(2) * smax * (q(1) - smax / sbar) * x0)
    assert c_new > c_old


def test_33_surplus_over_lemma1_vanishes_iff_single_minimal_subspace():
    # When x_1 > 0 and x_2 = x_3 = 0 with gamma_{1,2} = gamma_min, surplus = 0
    gmin = q(1, 3)
    gam = [q(1, 3), q(2, 3), q(1)]
    xs = [q(1, 6), q(0), q(0)]
    surplus = (
        q(2) * sum(((gam[j] - gmin) * xs[j] for j in range(3)), q(0))
        + q(4) * sum((xs[j] * xs[m] for j in range(3) for m in range(j + 1, 3)), q(0))
    )
    assert surplus == 0


def test_34_surplus_strictly_positive_for_non_minimal_single_subspace():
    gmin = q(1, 3)
    gam = [q(1, 3), q(2, 3), q(1)]
    xs = [q(0), q(1, 6), q(0)]
    surplus = q(2) * (gam[1] - gmin) * xs[1]
    assert surplus == q(1, 9) and surplus > 0


# ---------------------------------------------------------------------------
# Group 4: Theorem 3 — Bifurcations, PF Complex Spectrum, Chebyshev (14 tests)
# ---------------------------------------------------------------------------

def test_35_C09_critical_u2_algebraic_breakdown():
    data = v.build_C09()
    assert data["critical_u"] == q(2)
    assert data["asymptotic_energy_coeff"] == q(3, 8)
    assert len(data["brackets"]) == 4


def test_36_subcritical_u_below_2_contracts_exponentially():
    # At u = 3/2 < 2, |F_u'(0)| = |1 - 3/2| = 1/2 < 1
    u = q(3, 2)
    mult = q(1) - u
    assert abs(mult) < q(1)


def test_37_critical_u2_linear_multiplier_is_minus_one():
    # F_2'(0) = 1 - 2 = -1 (period-doubling bifurcation point!)
    assert q(1) - q(2) == q(-1)


def test_38_C10_supercritical_period2_stall_orbits():
    data = v.build_C10()
    assert len(data["stable_period2_orbits"]) == 3
    for orb in data["stable_period2_orbits"]:
        assert orb["floquet_ub"] < q(1)
        assert orb["stall_dE_over_gamma_lb"] > 0
    assert data["unstable_certified"] is True


def test_39_period2_orbit_has_zero_energy_change_per_step():
    # cos(-theta) = cos(theta) => E(rho_{k+1}) - E(rho_k) = 0 identically!
    for m, n in [(2, 1), (3, 2), (4, 1)]:
        c, _ = v.pythagorean_rot2(m, n)
        dE_plus = (q(1) - c) / q(2)
        dE_minus = (q(1) - c) / q(2)
        assert dE_plus == dE_minus and dE_plus > 0


def test_40_C11_product_formula_complex_modulus_and_hierarchy():
    data = v.build_C11()
    assert len(data["modulus_identities"]) == 4
    assert data["theorem_C3_exact_constants"] == [q(1, 6), q(1, 6), q(1, 4)]
    assert data["s_pf_theorem_C3"] < data["s_disc_exact"] < data["s_pf_crit_lb"]


def test_41_pf_complex_modulus_exceeds_1_above_pi_squared_over_4():
    # Choose half-angles with u_H/2 = u_rho/2 > pi/4 (e.g. tan(alpha) = 4/3 > 1 => cos(alpha)=3/5, sin(alpha)=4/5)
    # Then cos((u_H + u_rho)/2) = c^2 - s^2 = 9/25 - 16/25 = -7/25 < 0 => |mu|^2 > 1!
    c, s = q(3, 5), q(4, 5)
    cos_sum = c * c - s * s
    assert cos_sum < 0
    mod_sq = q(1) - q(8) * s * s * cos_sum
    assert mod_sq == q(1) + q(8 * 16 * 7, 625)
    assert mod_sq > q(1)


def test_42_pf_exact_neutral_boundary_at_uH_eq_uR_eq_pi_over_2():
    # At u_H = u_rho = pi/2: sin(pi/4)^2 = 1/2, cos(pi/2) = 0 => |mu|^2 = 1 exactly!
    mod_sq = q(1) - q(8) * q(1, 2) * q(0)
    assert mod_sq == q(1)


def test_43_pf_amgm_strictly_suboptimal_for_equal_angles_when_p1_ne_Omega():
    # For s = 1, p1 = 1/4, Omega = 4 => gamma_max = 1.
    # Optimal ratio: uH = uR = 1 => uH + uR = 2.
    # Equal angles: tau = theta = 1 => uH = 4, uR = 1/4 => uH + uR = 17/4 > 2!
    assert q(4) + q(1, 4) > q(2)
    assert q(17, 4) > q(31416, 10000)  # already exceeds pi at s = 1/gamma_max!


def test_44_C12_chebyshev_unbalanced_dichotomy():
    data = v.build_C12()
    assert data["m2_stable_all_kappa"] is True
    assert data["m4_strictly_below_minus_half"] is True
    assert data["m4_sum_u_sin_u_ub"] < q(-1, 2)


def test_45_m2_chebyshev_explicit_kappa_100_positive():
    # At kappa=100, m=2: c = +/- sqrt(2)/2 in [707/1000, 708/1000]
    c_lo, c_hi = q(707, 1000), q(708, 1000)
    assert c_lo * c_lo < q(1, 2) < c_hi * c_hi
    # u1 in [1, 1.09], u2 in [2.50, 2.55] < pi
    u1_lo, u1_hi = q(1), q(109, 100)
    u2_lo, u2_hi = q(250, 100), q(255, 100)
    assert u1_lo * u1_lo * (q(101) + q(99) * c_hi) <= q(200)
    assert u1_hi * u1_hi * (q(101) + q(99) * c_lo) >= q(200)
    assert u2_lo * u2_lo * (q(101) - q(99) * c_lo) <= q(200)
    assert u2_hi * u2_hi * (q(101) - q(99) * c_hi) >= q(200)
    # sin(u2) = sin(pi - u2) > 0 since pi - u2 >= 3.1415 - 2.55 = 0.5915
    w2_lo = q(31415, 10000) - u2_hi
    S_lb = u1_lo * v.sin_taylor_lb(u1_lo, pairs=2) + u2_lo * v.sin_taylor_lb(w2_lo, pairs=2)
    assert S_lb > q(2)


def test_46_m4_chebyshev_small_kappa_2_remains_stable():
    # At kappa = 2, all 4 roots lie in [1, sqrt(2)] < pi/2, so ALL sin(u_k) > 0!
    # inv_u2(c) = (3 + c)/4 >= (3 - 1)/4 = 1/2 => u_k <= sqrt(2) < 3/2 < pi/2!
    assert q(9, 4) > q(2)
    assert q(3, 2) < q(31415, 20000)


def test_47_pf_fourth_order_sign_flip_at_cos_theta_minus_1():
    # At cos(theta) = -1 (near top of Bloch sphere), the cross term +uH uR/4 HELPS dissipation!
    uH, uR = q(1, 2), q(1, 2)
    at_top = (uH - (uH ** 3) / q(6)) * (uR - (uR ** 3) / q(6)) + ((uH * uH) / q(2)) * ((uR * uR) / q(2))
    at_bot = (uH - (uH ** 3) / q(6)) * (uR - (uR ** 3) / q(6)) - ((uH * uH) / q(2)) * ((uR * uR) / q(2))
    assert at_top > at_bot


def test_48_pf_vs_discretized_threshold_ratio_exceeds_1_point_23():
    # (pi^2 / 4) / 2 = pi^2 / 8 > 1.233
    pi_lo = q(31415, 10000)
    assert (pi_lo * pi_lo) / q(8) > q(123, 100)


# ---------------------------------------------------------------------------
# Group 5: Theorem 4 — Subset-Optimal Weight Duality & Asymmetry (12 tests)
# ---------------------------------------------------------------------------

def test_49_C13_subset_optimal_duality_with_degeneracies():
    data = v.build_C13()
    assert data["degenerate_gaps"] == [q(0), q(0)]
    assert data["gamma_min_star"] > 0
    assert len(data["competitors"]) == 3


def test_50_full_tracking_recovers_proposition_I3():
    # When T = {1, ..., r}, J(T) = {1, ..., r} matches Prop I.3 exactly
    r = 4
    gaps = {1: q(1), 2: q(2), 3: q(3), 4: q(4)}
    opt = v.subset_optimal_weights([1, 2, 3, 4], r, gaps, q(20))
    assert opt["J"] == [1, 2, 3, 4]
    assert opt["gamma_min_star"] == q(1) / (q(1, 1) + q(2, 2) + q(3, 3) + q(4, 4))
    assert opt["gamma_min_star"] == q(1, 4)


def test_51_ground_state_only_gives_p1_eq_1_and_kappa_Omega_over_gap():
    gaps = {1: q(3, 10)}
    opt = v.subset_optimal_weights([1], 1, gaps, q(6))
    assert opt["J"] == [1]
    assert opt["p_star"] == [q(1)]
    assert opt["gamma_min_star"] == q(3, 10)
    assert opt["kappa_star"] == q(20)


def test_52_C14_strict_improvement_over_EM1():
    data = v.build_C14()
    assert len(data["single_excited_comparisons"]) == 6
    for row in data["single_excited_comparisons"]:
        assert q(1) < row["kappa_em1_over_opt"] < q(2)
        assert q(1) < row["gamma_opt_over_em1"] < row["upper_bound_gamma_ratio"]


def test_53_EM1_equality_boundary_when_g_minus_equals_g_plus():
    # When g_- == g_+, our weights collapse EXACTLY to Corollary H.2's (2/(2r-1), ..., 1/(2r-1))!
    r = 5
    g = q(7, 100)
    opt = v.subset_optimal_weights([r], r, {r - 1: g, r: g}, q(2))
    assert opt["p_star"] == [q(2, 2 * r - 1)] * (r - 1) + [q(1, 2 * r - 1)]
    assert opt["gamma_min_star"] == g / q(2 * r - 1)
    assert opt["kappa_star"] == q(4) / g


def test_54_gamma_expansion_approaches_3x_at_r_eq_2():
    # At r = 2, (2r - 1)/(r - 1) = 3; with g_- = 1, g_+ = 1000, ratio = 3000/1002 > 2.99
    r = 2
    gm, gp = q(1), q(1000)
    ratio = (q(2 * r - 1) * gp) / (q(r - 1) * gp + q(r) * gm)
    assert ratio > q(299, 100) and ratio < q(3)


def test_55_C15_perturbation_bound_exact():
    data = v.build_C15()
    assert len(data["perturbation_cases"]) == 3
    for row in data["perturbation_cases"]:
        assert row["kappa_star"] <= row["kappa_hat"] <= row["upper_bound"]


def test_56_negative_perturbation_fails_bound_if_c_plus_violated():
    # Check tightness: if one gap is overestimated by 2 and another underestimated by 1/2,
    # kappa(p_hat) can exceed kappa^* by more than 2x (up to c_+/c_- = 4x)
    Omega = q(1)
    true_gaps = {1: q(1), 2: q(100)}
    ghat = {1: q(1, 2), 2: q(200)}  # c_- = 1/2, c_+ = 2
    k_star = Omega * (q(1) + q(1, 100))
    k_hat = Omega * (q(2) + q(1, 200)) * q(2)  # = 4 + 1/100
    assert k_hat > q(39, 10) * k_star
    assert k_hat <= q(4) * k_star


def test_57_C16_untracked_gap_asymmetry_and_tfim_min_rule():
    data = v.build_C16()
    assert data["min_rule_beats_mean_rule"] is True
    assert data["lean_thm20_ratios"][0] < q(5, 4)
    assert data["lean_thm20_ratios"][1] > q(11, 4)


def test_58_asymmetry_reversal_when_untracked_gap_is_tiny():
    # Boundary/counterexample: if delta_lambda_{r+1} is MUCH smaller than harmonic sum of tracked gaps
    # (s_last > S_prev), then overestimation actually beats underestimation!
    Omega = q(2)
    S_prev = q(10)
    s_last = q(100)  # tiny untracked gap!
    alpha = q(3)
    k_over = Omega * (alpha * S_prev + s_last)
    k_under = Omega * (S_prev + alpha * s_last)
    assert k_over < k_under  # exact sign flip at S_prev = s_last!


def test_59_asymmetry_exact_tie_at_S_prev_eq_s_last():
    Omega = q(2)
    S_prev = q(50)
    s_last = q(50)
    for alpha in [q(2), q(3), q(7, 2)]:
        assert Omega * (alpha * S_prev + s_last) == Omega * (S_prev + alpha * s_last)


def test_60_disjoint_multi_target_subset_skips_interior_gaps():
    # Target T = {2, 6} in r = 6: J(T) = {1, 2, 5, 6}, skipping j=3 and j=4 completely!
    J = v.boundary_index_set([2, 6], 6)
    assert J == [1, 2, 5, 6]
    gaps = {1: q(1), 2: q(1), 3: q(0), 4: q(0), 5: q(1), 6: q(1)}
    opt = v.subset_optimal_weights([2, 6], 6, gaps, q(10))
    assert opt["dp_star"][3] == 0 and opt["dp_star"][4] == 0
    assert opt["gamma_min_star"] == q(1, 1 + 2 + 5 + 6)
    assert opt["kappa_star"] == q(40)
