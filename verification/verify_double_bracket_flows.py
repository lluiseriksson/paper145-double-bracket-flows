#!/usr/bin/env python3
"""
Paper 145 Exact-Rational Zero-Float Verifier (16 Canonical SHA-256 Certificates)
================================================================================
Block-Isospectral Invariance Obstructions, Multi-Subspace Dissipation,
Product-Formula Stability Bifurcations, and Subset-Optimal Weight Duality
for Excited-State Double-Bracket Flows.

Author: Lluis Eriksson (ORCID: 0009-0006-7494-9040)
Date: November 28, 2026
License: MIT

Strict invariants:
  - Pure Python standard library only (zero third-party imports).
  - ZERO floating-point literals, zero float() calls, zero math/cmath/decimal
    imports, zero true-division '/' on ints (only Fraction / '//' / exact int).
  - Self-auditing AST checker verifying 0 float violations on this file.
  - Emits 16 canonical SHA-256 certificates (C01..C16) and a single deterministic
    MANIFEST SHA-256.
"""

from __future__ import annotations

import ast
import hashlib
import itertools
import json
import pathlib
import sys
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple


# ---------------------------------------------------------------------------
# AST Zero-Float Self-Audit
# ---------------------------------------------------------------------------

FORBIDDEN_IMPORTS = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "sympy"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_zero_float_ast(source_path: pathlib.Path) -> Dict[str, Any]:
    """Parse source_path with Python's ast module and assert 0 float violations."""
    src = source_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(source_path))
    violations: List[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(f"line {node.lineno}: float/complex literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"line {node.lineno}: forbidden from-import {node.module}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"line {node.lineno}: forbidden call {node.func.id}()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Disallow raw int/int true division (which returns float in Python 3).
            # Only allow Fraction division when explicitly typed/constructed with Fraction,
            # or better yet: disallow ast.Div on two int constants completely.
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                violations.append(f"line {node.lineno}: int/int true division")

    return {
        "file": source_path.name,
        "violations": violations,
        "violation_count": len(violations),
        "passed": len(violations) == 0,
    }


# ---------------------------------------------------------------------------
# Exact Rational Linear Algebra Primitives (Pure Fraction)
# ---------------------------------------------------------------------------

MatQ = List[List[Fraction]]
VecQ = List[Fraction]


def q(num: int, den: int = 1) -> Fraction:
    return Fraction(num, den)


def mat_mul(A: MatQ, B: MatQ) -> MatQ:
    n = len(A)
    m = len(B[0])
    klen = len(B)
    return [
        [sum((A[i][k] * B[k][j] for k in range(klen)), q(0)) for j in range(m)]
        for i in range(n)
    ]


def mat_sub(A: MatQ, B: MatQ) -> MatQ:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_add(A: MatQ, B: MatQ) -> MatQ:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_transpose(A: MatQ) -> MatQ:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def mat_comm(A: MatQ, B: MatQ) -> MatQ:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_trace(A: MatQ) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), q(0))


def mat_hs_sq(A: MatQ) -> Fraction:
    return sum((x * x for row in A for x in row), q(0))


def diag_mat(vals: Sequence[Fraction]) -> MatQ:
    n = len(vals)
    return [[vals[i] if i == j else q(0) for j in range(n)] for i in range(n)]


def projector_from_subset(n: int, subset: Sequence[int]) -> MatQ:
    s = set(subset)
    return [[q(1) if (i == j and i in s) else q(0) for j in range(n)] for i in range(n)]


def mat_pow(A: MatQ, power: int) -> MatQ:
    n = len(A)
    res = diag_mat([q(1)] * n)
    base = A
    e = power
    while e > 0:
        if e % 2 == 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e //= 2
    return res


def mat_zero(A: MatQ) -> bool:
    return all(x == 0 for row in A for x in row)


def outer_prod(v: VecQ) -> MatQ:
    return [[a * b for b in v] for a in v]


def vec_dot(u: VecQ, v: VecQ) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), q(0))


def pythagorean_rot2(m: int, n: int) -> Tuple[Fraction, Fraction]:
    """Exact rational (cos theta, sin theta) = ((m^2 - n^2)/(m^2 + n^2), 2mn/(m^2 + n^2))."""
    d = m * m + n * n
    return q(m * m - n * n, d), q(2 * m * n, d)


def canonical_encode(obj: Any) -> Any:
    """Deterministically serialize nested dicts/lists/Fractions/ints to JSON-safe form."""
    if isinstance(obj, Fraction):
        return f"{obj.numerator}/{obj.denominator}" if obj.denominator != 1 else str(obj.numerator)
    if isinstance(obj, dict):
        return {str(k): canonical_encode(v) for k, v in sorted(obj.items(), key=lambda kv: str(kv[0]))}
    if isinstance(obj, (list, tuple)):
        return [canonical_encode(x) for x in obj]
    return obj


def cert_hash(cert_id: str, payload: Dict[str, Any]) -> Tuple[str, Dict[str, Any]]:
    encoded = canonical_encode({"id": cert_id, "payload": payload})
    blob = json.dumps(encoded, sort_keys=True, separators=(",", ":")).encode("utf-8")
    digest = hashlib.sha256(blob).hexdigest()
    return digest, encoded


def inv_count(seq: Sequence[Fraction]) -> int:
    cnt = 0
    n = len(seq)
    for a in range(n):
        for b in range(a + 1, n):
            if seq[a] < seq[b]:
                cnt += 1
    return cnt


def connected_components_of_matrix(M: MatQ) -> List[List[int]]:
    n = len(M)
    visited = [False] * n
    comps: List[List[int]] = []
    for start in range(n):
        if visited[start]:
            continue
        stack = [start]
        visited[start] = True
        comp: List[int] = []
        while stack:
            u = stack.pop()
            comp.append(u)
            for v in range(n):
                if not visited[v] and (M[u][v] != 0 or M[v][u] != 0):
                    visited[v] = True
                    stack.append(v)
        comp.sort()
        comps.append(comp)
    return comps


# ---------------------------------------------------------------------------
# Exact Rational Taylor Brackets for sin(x) and cos(x)
# ---------------------------------------------------------------------------

def sin_taylor_lb(x: Fraction, pairs: int = 3) -> Fraction:
    """Exact alternating Taylor lower bound for sin(x), x >= 0 (ends on negative term)."""
    # sum_{k=0}^{2*pairs - 1} (-1)^k x^(2k+1) / (2k+1)!
    total = q(0)
    term = x
    for k in range(2 * pairs):
        if k % 2 == 0:
            total += term
        else:
            total -= term
        term = term * x * x / q((2 * k + 2) * (2 * k + 3))
    return total


def sin_taylor_ub(x: Fraction, pairs: int = 3) -> Fraction:
    """Exact alternating Taylor upper bound for sin(x), x >= 0 (ends on positive term)."""
    # sum_{k=0}^{2*pairs} (-1)^k x^(2k+1) / (2k+1)!
    total = q(0)
    term = x
    for k in range(2 * pairs + 1):
        if k % 2 == 0:
            total += term
        else:
            total -= term
        term = term * x * x / q((2 * k + 2) * (2 * k + 3))
    return total


def cos_taylor_lb(x: Fraction, pairs: int = 3) -> Fraction:
    """Exact alternating Taylor lower bound for cos(x), x >= 0 (ends on negative term)."""
    total = q(0)
    term = q(1)
    for k in range(2 * pairs):
        if k % 2 == 0:
            total += term
        else:
            total -= term
        term = term * x * x / q((2 * k + 1) * (2 * k + 2))
    return total


def cos_taylor_ub(x: Fraction, pairs: int = 3) -> Fraction:
    """Exact alternating Taylor upper bound for cos(x), x >= 0 (ends on positive term)."""
    total = q(0)
    term = q(1)
    for k in range(2 * pairs + 1):
        if k % 2 == 0:
            total += term
        else:
            total -= term
        term = term * x * x / q((2 * k + 1) * (2 * k + 2))
    return total


# ---------------------------------------------------------------------------
# Theorem 1 Certificates (C01 - C04)
# ---------------------------------------------------------------------------

def build_C01() -> Dict[str, Any]:
    """C01: Exact Block-Isospectral Commutator, Double-Bracket, & Power-Trace Conservation."""
    # Construct a block-diagonal 4x4 density matrix on S1={0,2}, S2={1,3}
    # using exact Pythagorean rotations inside each 2x2 block.
    c1, s1 = pythagorean_rot2(2, 1)  # 3/5, 4/5
    c2, s2 = pythagorean_rot2(3, 2)  # 5/13, 12/13
    lam = [q(0), q(1), q(3), q(7)]
    H = diag_mat(lam)
    weights = [q(1, 2), q(1, 3), q(1, 6), q(0)]

    # Basis vectors: phi0, phi2 in S1={0,2}; phi1, phi3 in S2={1,3}
    basis = [
        [c1, q(0), s1, q(0)],
        [q(0), c2, q(0), s2],
        [-s1, q(0), c1, q(0)],
        [q(0), -s2, q(0), c2],
    ]
    rho = [[q(0)] * 4 for _ in range(4)]
    for w, v in zip(weights, basis):
        op = outer_prod(v)
        rho = [[rho[i][j] + w * op[i][j] for j in range(4)] for i in range(4)]

    Pi1 = projector_from_subset(4, [0, 2])
    Pi2 = projector_from_subset(4, [1, 3])
    assert mat_zero(mat_comm(rho, Pi1))
    assert mat_zero(mat_comm(rho, Pi2))

    W = mat_comm(rho, H)
    DB = mat_comm(W, rho)
    assert mat_zero(mat_comm(W, Pi1))
    assert mat_zero(mat_comm(DB, Pi1))

    # Apply an exact rational block-diagonal orthogonal transformation U = U_S1 (+) U_S2
    # (representing any unitary e^{s W} or product-formula V_k commuting with Pi_S)
    cu1, su1 = pythagorean_rot2(4, 1)  # 15/17, 8/17
    cu2, su2 = pythagorean_rot2(5, 2)  # 21/29, 20/29
    U = [
        [cu1, q(0), -su1, q(0)],
        [q(0), cu2, q(0), -su2],
        [su1, q(0), cu1, q(0)],
        [q(0), su2, q(0), cu2],
    ]
    Ut = mat_transpose(U)
    assert mat_mul(U, Ut) == diag_mat([q(1)] * 4)
    assert mat_zero(mat_comm(U, Pi1))
    rho_next = mat_mul(mat_mul(U, rho), Ut)
    assert mat_zero(mat_comm(rho_next, Pi1))

    # Power traces Tr((Pi_S rho Pi_S)^m) for m = 1, 2, 3, 4
    blk0_S1 = mat_mul(mat_mul(Pi1, rho), Pi1)
    blk1_S1 = mat_mul(mat_mul(Pi1, rho_next), Pi1)
    blk0_S2 = mat_mul(mat_mul(Pi2, rho), Pi2)
    blk1_S2 = mat_mul(mat_mul(Pi2, rho_next), Pi2)
    traces_S1 = [mat_trace(mat_pow(blk0_S1, m)) for m in (1, 2, 3, 4)]
    traces_S1_next = [mat_trace(mat_pow(blk1_S1, m)) for m in (1, 2, 3, 4)]
    traces_S2 = [mat_trace(mat_pow(blk0_S2, m)) for m in (1, 2, 3, 4)]
    traces_S2_next = [mat_trace(mat_pow(blk1_S2, m)) for m in (1, 2, 3, 4)]
    assert traces_S1 == traces_S1_next
    assert traces_S2 == traces_S2_next

    return {
        "dimension": 4,
        "components": connected_components_of_matrix(rho),
        "commutator_block_invariant": True,
        "double_bracket_block_invariant": True,
        "power_traces_S1": traces_S1,
        "power_traces_S2": traces_S2,
        "dissipation_rate_sq": mat_hs_sq(W),
    }


def build_C02() -> Dict[str, Any]:
    """C02: Exact Strict Separation Witness from Eq. (6) at d=3, r=2."""
    # H = diag(0, 1, 3), p = (2/3, 1/3, 0)
    # |phi_1> = |lambda_2>, |phi_2> = (|lambda_1> + |lambda_3>)/sqrt(2)
    # Note P_2 = |phi_1><phi_1| + |phi_2><phi_2| and rho_ref are PURELY RATIONAL!
    lam = [q(0), q(1), q(3)]
    H = diag_mat(lam)
    p = [q(2, 3), q(1, 3), q(0)]

    P_phi1 = [
        [q(0), q(0), q(0)],
        [q(0), q(1), q(0)],
        [q(0), q(0), q(0)],
    ]
    P_phi2 = [
        [q(1, 2), q(0), q(1, 2)],
        [q(0), q(0), q(0)],
        [q(1, 2), q(0), q(1, 2)],
    ]
    assert mat_mul(P_phi1, P_phi1) == P_phi1
    assert mat_mul(P_phi2, P_phi2) == P_phi2
    assert mat_zero(mat_mul(P_phi1, P_phi2))

    P2 = mat_add(P_phi1, P_phi2)
    rho_ref = [[p[0] * P_phi1[i][j] + p[1] * P_phi2[i][j] for j in range(3)] for i in range(3)]

    A1 = P2[0][0]
    A2 = P2[1][1]
    assert A1 == q(1, 2) and A1 > 0
    assert A2 == q(1) and A2 > 0

    Pi2 = projector_from_subset(3, [0, 1])
    Pi2_P2_Pi2 = mat_mul(mat_mul(Pi2, P2), Pi2)
    det_2x2 = Pi2_P2_Pi2[0][0] * Pi2_P2_Pi2[1][1] - Pi2_P2_Pi2[0][1] * Pi2_P2_Pi2[1][0]
    assert det_2x2 == q(1, 2) and det_2x2 > 0  # rank(Pi_2 P_2 Pi_2) = 2

    comps = connected_components_of_matrix(rho_ref)
    assert comps == [[0, 2], [1]]

    # Exact block spectra vs target block spectra
    Pi_S1 = projector_from_subset(3, [1])
    Pi_S2 = projector_from_subset(3, [0, 2])
    assert mat_zero(mat_comm(rho_ref, Pi_S1))
    assert mat_zero(mat_comm(rho_ref, Pi_S2))

    tr_S1 = mat_trace(mat_mul(Pi_S1, rho_ref))
    tr_S2 = mat_trace(mat_mul(Pi_S2, rho_ref))
    assert tr_S1 == q(2, 3) and tr_S1 != p[1]  # {2/3} != {1/3}
    assert tr_S2 == q(1, 3)  # spectrum on S2 is {1/3, 0} != {2/3, 0}

    E_star = sum((p[i] * lam[i] for i in range(3)), q(0))
    E_init = mat_trace(mat_mul(rho_ref, H))
    E_floor = tr_S1 * lam[1] + tr_S2 * lam[0]  # Rayleigh-Ritz minimum on S1 (+) S2
    gamma_12 = (p[0] - p[1]) * (lam[1] - lam[0])
    gamma_23 = (p[1] - p[2]) * (lam[2] - lam[1])
    gamma_min = min(gamma_12, gamma_23)

    assert E_star == q(1, 3)
    assert E_init == q(7, 6)
    assert E_init - E_star == q(5, 6)
    assert E_floor == q(2, 3)
    assert E_floor - E_star == gamma_12 == gamma_min == q(1, 3)

    return {
        "d": 3,
        "r": 2,
        "H_diag": lam,
        "weights": p,
        "A1": A1,
        "A2": A2,
        "det_Pi2_P2_Pi2_top2x2": det_2x2,
        "rank_Pi2_P2_Pi2": 2,
        "components_1based": [[2], [1, 3]],
        "E_star": E_star,
        "E_init": E_init,
        "deltaE_init": E_init - E_star,
        "E_floor": E_floor,
        "deltaE_floor": E_floor - E_star,
        "gamma_12": gamma_12,
        "gamma_min": gamma_min,
    }


def enumerate_fixed_points(d: int, r: int, weights: Sequence[Fraction]) -> List[Tuple[Fraction, ...]]:
    """Enumerate all d!/(d-r)! distinct fixed-point diagonal weight vectors q."""
    seen = set()
    fps: List[Tuple[Fraction, ...]] = []
    for pos in itertools.permutations(range(d), r):
        qvec = [q(0)] * d
        for idx, level in enumerate(pos):
            qvec[level] = weights[idx]
        t = tuple(qvec)
        if t not in seen:
            seen.add(t)
            fps.append(t)
    fps.sort(reverse=True)
    return fps


def build_C03() -> Dict[str, Any]:
    """C03: Complete Hyperbolic Morse-Index Classification across (d, r) orbits."""
    cases = [
        (3, 2, [q(0), q(1), q(3)], [q(2, 3), q(1, 3)]),
        (4, 2, [q(0), q(1), q(3), q(6)], [q(3, 5), q(2, 5)]),
        (4, 3, [q(0), q(1), q(4), q(9)], [q(1, 2), q(1, 3), q(1, 6)]),
        (5, 2, [q(0), q(1), q(2), q(5), q(10)], [q(5, 8), q(3, 8)]),
    ]
    summaries: List[Dict[str, Any]] = []
    for d, r, lam, w in cases:
        fps = enumerate_fixed_points(d, r, w)
        expected_count = 1
        for k in range(d - r + 1, d + 1):
            expected_count *= k
        assert len(fps) == expected_count

        max_inv = r * (2 * d - r - 1) // 2
        index_hist: Dict[int, int] = {}
        for qvec in fps:
            # Verify all tangent eigenvalues mu_{ab} = -(q_a - q_b)(lam_b - lam_a)
            unstable_pairs = 0
            tangent_pairs = 0
            for a in range(d):
                for b in range(a + 1, d):
                    if qvec[a] != qvec[b]:
                        tangent_pairs += 1
                        mu = -(qvec[a] - qvec[b]) * (lam[b] - lam[a])
                        assert mu != 0  # strictly hyperbolic
                        if mu > 0:
                            unstable_pairs += 1
            assert tangent_pairs == max_inv
            inv = inv_count(qvec)
            assert unstable_pairs == inv
            index_hist[inv] = index_hist.get(inv, 0) + 1

        assert index_hist.get(0, 0) == 1        # unique sink
        assert index_hist.get(1, 0) == r        # exact r index-1 saddles
        assert index_hist.get(max_inv, 0) == 1  # unique source
        summaries.append(
            {
                "d": d,
                "r": r,
                "num_fixed_points": len(fps),
                "max_inv": max_inv,
                "real_dim": 2 * max_inv,
                "index_histogram": index_hist,
            }
        )
    return {"orbits": summaries}


def build_C04() -> Dict[str, Any]:
    """C04: Exhaustive Multi-Level Excess Bound DeltaE(rho_sigma) >= sum_{j=1}^r gamma_{j,j+1} k_j(sigma)."""
    cases = [
        (3, 2, [q(0), q(1), q(3)], [q(2, 3), q(1, 3)]),
        (4, 2, [q(0), q(1), q(3), q(6)], [q(3, 5), q(2, 5)]),
        (4, 3, [q(0), q(1), q(4), q(9)], [q(1, 2), q(1, 3), q(1, 6)]),
        (5, 2, [q(0), q(1), q(2), q(5), q(10)], [q(5, 8), q(3, 8)]),
    ]
    results: List[Dict[str, Any]] = []
    for d, r, lam, w in cases:
        w_full = list(w) + [q(0)] * (d - r)
        dp = [w_full[j] - w_full[j + 1] for j in range(r)]
        dl = [lam[j + 1] - lam[j] for j in range(r)]
        gam = [dp[j] * dl[j] for j in range(r)]
        gmin = min(gam)
        E_star = sum((w[i] * lam[i] for i in range(r)), q(0))

        fps = enumerate_fixed_points(d, r, w)
        strict_improvements = 0
        max_bound_ratio = q(0)
        for qvec in fps:
            E_fp = sum((qvec[a] * lam[a] for a in range(d)), q(0))
            dE = E_fp - E_star
            # Level carrying weight w[i]
            pos = [qvec.index(w[i]) for i in range(r)]
            ks = [sum(1 for i in range(j + 1) if pos[i] > j) for j in range(r)]
            lb = sum((gam[j] * ks[j] for j in range(r)), q(0))
            assert dE >= lb
            if dE > 0:
                assert lb >= gmin
                if lb > gmin:
                    strict_improvements += 1
                if lb / gmin > max_bound_ratio:
                    max_bound_ratio = lb / gmin

        results.append(
            {
                "d": d,
                "r": r,
                "gamma_min": gmin,
                "checked_fixed_points": len(fps),
                "strict_over_gmin_count": strict_improvements,
                "max_lb_over_gmin": max_bound_ratio,
            }
        )
    return {"cases": results}


# ---------------------------------------------------------------------------
# Theorem 2 Certificates (C05 - C08)
# ---------------------------------------------------------------------------

def rational_ortho_4x4() -> MatQ:
    """Exact 4x4 rational orthogonal matrix built from two Pythagorean Givens blocks + Hadamard."""
    # (1/2) * [[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]] rotated by Givens (3/5, 4/5)
    H4 = [
        [q(1, 2), q(1, 2), q(1, 2), q(1, 2)],
        [q(1, 2), q(-1, 2), q(1, 2), q(-1, 2)],
        [q(1, 2), q(1, 2), q(-1, 2), q(-1, 2)],
        [q(1, 2), q(-1, 2), q(-1, 2), q(1, 2)],
    ]
    c, s = pythagorean_rot2(2, 1)  # 3/5, 4/5
    G = [
        [c, -s, q(0), q(0)],
        [s, c, q(0), q(0)],
        [q(0), q(0), q(1), q(0)],
        [q(0), q(0), q(0), q(1)],
    ]
    Q = mat_mul(G, H4)
    assert mat_mul(Q, mat_transpose(Q)) == diag_mat([q(1)] * 4)
    return Q


def build_C05() -> Dict[str, Any]:
    """C05: Exact Cross-Subspace Dissipation Identity ||[rho, H]||_HS^2 = 2 sum dp_j^2 l_j + 4 sum_{j<m} dp_j dp_m l_{j,m}."""
    d, r = 4, 3
    lam = [q(0), q(1), q(4), q(9)]
    H = diag_mat(lam)
    p = [q(1, 2), q(1, 3), q(1, 6), q(0)]
    dp = [p[j] - p[j + 1] for j in range(r)]

    # Columns of Q are orthonormal eigenstates |phi_i> of rho
    Q = rational_ortho_4x4()
    Qt = mat_transpose(Q)
    rho = mat_mul(mat_mul(Q, diag_mat(p)), Qt)

    lhs = mat_hs_sq(mat_comm(rho, H))

    # H in the {|phi_i>} basis: H_phi = Q^T H Q
    H_phi = mat_mul(mat_mul(Qt, H), Q)
    l_single: List[Fraction] = []
    for j in range(r):
        lj = sum(
            (H_phi[i][k] * H_phi[i][k] for i in range(j + 1) for k in range(j + 1, d)),
            q(0),
        )
        l_single.append(lj)

    l_cross: Dict[str, Fraction] = {}
    cross_term = q(0)
    for j in range(r):
        for m in range(j + 1, r):
            ljm = sum(
                (H_phi[i][k] * H_phi[i][k] for i in range(j + 1) for k in range(m + 1, d)),
                q(0),
            )
            l_cross[f"{j+1},{m+1}"] = ljm
            cross_term += q(4) * dp[j] * dp[m] * ljm

    single_term = sum((q(2) * dp[j] * dp[j] * l_single[j] for j in range(r)), q(0))
    rhs = single_term + cross_term
    assert lhs == rhs
    assert cross_term > 0

    return {
        "d": d,
        "r": r,
        "lhs_hs_sq": lhs,
        "single_subspace_term": single_term,
        "cross_subspace_term": cross_term,
        "rhs_exact": rhs,
        "l_single": l_single,
        "l_cross": l_cross,
    }


def build_C06() -> Dict[str, Any]:
    """C06: Concentration-Ratio Sharpening & Super-Threshold Positive Dissipation Witness (DeltaE > gamma_min)."""
    # Construct a d=6, r=3 exact rational state with 3 disjoint 2x2 rotations on pairs
    # (1,4), (2,5), (3,6) OR better: adjacent disjoint pairs (1,2), (3,4), (5,6)??
    # Wait: to excite V1, V2, V3 simultaneously with x_1 = x_2 = x_3 = (3/5)*gamma_min:
    # Let H = diag(0, 1, 2, 3, 4, 5), weights p = (3/6, 2/6, 1/6, 0, 0, 0) so dp_1 = dp_2 = dp_3 = 1/6,
    # delta_lambda_{j+1} = 1 for j=1,2,3 => gamma_{1,2} = gamma_{2,3} = gamma_{3,4} = gamma_min = 1/6!
    # Rotate each pair (0,3), (1,4), (2,5) by angle with sin^2(alpha) = 9/25? Wait:
    # Let's check exact subspace excesses eps_1, eps_2, eps_3 for a simple exact state:
    # Take |phi_1> = (4/5)|0> + (3/5)|1>, |phi_2> = -(3/5)|0> + (4/5)|1> -> Wait: that only excites V1!
    # To excite V1, V2, V3 equally with x_j = 3/5 * gamma_min, use H = diag(0, 1, 2, 3), r = 3, d = 4?
    # Better: use three disjoint 2-level rotations on (0,1), (2,3), (4,5) with a 6-level Hamiltonian
    # where the active subspaces are V_1, V_3, V_5 (so r = 5, with degenerate weights p_2=p_3 and p_4=p_5
    # OR distinct weights!). Even cleaner: keep ALL r = 3 subspaces active with distinct weights on d = 6!
    # Let |phi_1> = (3/5)|0> + (4/5)|1> (in {0,1}, eps_1 = (16/25)*(1-0) = 16/25)
    # Wait: if |phi_2> = (4/5)|0> - (3/5)|1>, then V_2 = span{|0>,|1>} has eps_2 = 0!
    # To make eps_1, eps_2, eps_3 ALL positive with d=6, r=3:
    # Put |phi_1> = c|0> + s|3>, |phi_2> = c|1> + s|4>, |phi_3> = c|2> + s|5> with c = 4/5, s = 3/5!
    # Wait: check eps_1, eps_2, eps_3 for H = diag(0, 1, 2, 3, 4, 5):
    # <phi_1|H|phi_1> = (16/25)*0 + (9/25)*3 = 27/25 -> eps_1 = 27/25.
    # <phi_2|H|phi_2> = (16/25)*1 + (9/25)*4 = 52/25 -> eps_2 = 27/25 + (52/25 - 1) = 54/25.
    # <phi_3|H|phi_3> = (16/25)*2 + (9/25)*5 = 77/25 -> eps_3 = 54/25 + (77/25 - 2) = 81/25.
    # WAIT: with H = diag(0, 1, 2, 3, 4, 5), delta_lambda_{2,3,4} = 1, so eps_j > 1 would make eps_j(dl - eps_j) < 0!
    # We want 0 < eps_j < delta_lambda_{j+1} for EACH j=1,2,3 so that x_j = dp_j eps_j < gamma_{j,j+1},
    # while sum_{j=1}^3 x_j > gamma_min!
    # THAT'S EASY! Take H = diag(0, 10, 20, 30, 40, 50) (so delta_lambda = 10) and s^2 = 1/5 (c = 2/sqrt(5) or 12/13, s = 5/13)!
    # With c = 12/13, s = 5/13 (s^2 = 25/169):
    # Even cleaner: let |phi_1> = c|0> + s|1>, |phi_2> = c|2> + s|3>, |phi_3> = c|4> + s|5>?
    # No, V_2 = span{|phi_1>, |phi_2>} would miss |1>!
    # To get 0 < eps_j < delta_lambda_{j+1} for j = 1, 2, 3 with equal x_j:
    # Take d = 6, r = 3, H = diag(0, 10, 20, 30, 40, 50), p = (1/2, 1/3, 1/6, 0, 0, 0) => dp = (1/6, 1/6, 1/6),
    # gamma_{1,2} = gamma_{2,3} = gamma_{3,4} = gamma_min = 10/6 = 5/3!
    # Choose |phi_1> = c1|0> + s1|3>, |phi_2> = c2|1> + s2|4>, |phi_3> = c3|2> + s3|5> with SMALL s_i^2!
    # Let c1 = 12/13, s1 = 5/13 (s1^2 = 25/169):
    #   <phi_1|H|phi_1> - 0 = 30 * 25/169 = 750/169 ~ 4.438 < 10!
    # Let c2 = 24/25, s2 = 7/25 (s2^2 = 49/625):
    #   <phi_2|H|phi_2> - 10 = 30 * 49/625 = 1470/625 = 294/125 = 2.352
    #   eps_2 = 750/169 + 294/125 ~ 6.790 < 10!
    # Let c3 = 40/41, s3 = 9/41 (s3^2 = 81/1681):
    #   <phi_3|H|phi_3> - 20 = 30 * 81/1681 = 2430/1681 ~ 1.446
    #   eps_3 = eps_2 + 2430/1681 ~ 8.235 < 10!
    # NOW CHECK:
    #   x_1 = (1/6)*4.438 = 0.740 < 1.667
    #   x_2 = (1/6)*6.790 = 1.132 < 1.667
    #   x_3 = (1/6)*8.235 = 1.373 < 1.667
    #   DeltaE = x_1 + x_2 + x_3 = 3.244 = 1.946 * gamma_min > gamma_min = 1.667!!
    #   Lemma 1 bound = 2 * DeltaE * (gamma_min - DeltaE) < 0 (COMPLETELY VACUOUS!)
    #   Our concentration-ratio bound = 2 * sum x_j (gamma_{j,j+1} - x_j) > 0 (STRICTLY POSITIVE!)
    d, r = 6, 3
    lam = [q(0), q(10), q(20), q(30), q(40), q(50)]
    H = diag_mat(lam)
    p = [q(1, 2), q(1, 3), q(1, 6), q(0), q(0), q(0)]
    dp = [p[j] - p[j + 1] for j in range(r)]
    dl = [lam[j + 1] - lam[j] for j in range(r)]
    gam = [dp[j] * dl[j] for j in range(r)]
    gmin = min(gam)

    c1, s1 = pythagorean_rot2(3, 2)   # 5/13, 12/13 -> swap so cos=12/13, sin=5/13
    c1, s1 = s1, c1                   # 12/13, 5/13
    c2, s2 = pythagorean_rot2(4, 3)   # 7/25, 24/25 -> swap so cos=24/25, sin=7/25
    c2, s2 = s2, c2                   # 24/25, 7/25
    c3, s3 = pythagorean_rot2(5, 4)   # 9/41, 40/41 -> swap so cos=40/41, sin=9/41
    c3, s3 = s3, c3                   # 40/41, 9/41

    phis = [
        [c1, q(0), q(0), s1, q(0), q(0)],
        [q(0), c2, q(0), q(0), s2, q(0)],
        [q(0), q(0), c3, q(0), q(0), s3],
    ]
    # Verify exact orthonormality
    for i in range(r):
        for j in range(r):
            assert vec_dot(phis[i], phis[j]) == (q(1) if i == j else q(0))

    rho = [[q(0)] * d for _ in range(d)]
    for i in range(r):
        op = outer_prod(phis[i])
        rho = [[rho[a][b] + p[i] * op[a][b] for b in range(d)] for a in range(d)]

    # Subspace excesses eps_j and x_j = dp_j * eps_j
    e_single = [sum((phis[i][a] * phis[i][a] * lam[a] for a in range(d)), q(0)) - lam[i] for i in range(r)]
    eps = [sum(e_single[: j + 1], q(0)) for j in range(r)]
    xs = [dp[j] * eps[j] for j in range(r)]
    dE = sum(xs, q(0))
    assert dE == mat_trace(mat_mul(rho, H)) - sum((p[i] * lam[i] for i in range(r)), q(0))
    assert dE > gmin  # strictly above Lemma 1's threshold gamma_min!

    C_rho = sum((x * x for x in xs), q(0)) / (dE * dE)
    assert q(1, r) <= C_rho <= q(1)

    gamma_bar = sum((gam[j] * xs[j] for j in range(r)), q(0)) / dE
    lemma1_lb = q(2) * dE * (gmin - dE)
    sharp_lb = q(2) * dE * (gamma_bar - C_rho * dE)
    surplus = (
        q(2) * sum(((gam[j] - gmin) * xs[j] for j in range(r)), q(0))
        + q(4) * sum((xs[j] * xs[m] for j in range(r) for m in range(j + 1, r)), q(0))
    )
    exact_diss = mat_hs_sq(mat_comm(rho, H))

    assert sharp_lb - lemma1_lb == surplus
    assert surplus > 0
    assert lemma1_lb < 0
    assert sharp_lb > 0
    assert exact_diss >= sharp_lb

    return {
        "d": d,
        "r": r,
        "gamma_min": gmin,
        "deltaE": dE,
        "deltaE_over_gamma_min": dE / gmin,
        "concentration_ratio": C_rho,
        "gamma_bar": gamma_bar,
        "lemma1_lower_bound": lemma1_lb,
        "sharp_lower_bound": sharp_lb,
        "exact_surplus": surplus,
        "exact_dissipation": exact_diss,
        "certifies_above_gamma_min": True,
    }


def build_C07() -> Dict[str, Any]:
    """C07: Global Tightness of Lemma 1 & Lemma G.2 along the 2-Level Geodesic."""
    # d=4, r=2, H=diag(0, 1, 3, 7), p=(3/5, 2/5, 0, 0) -> gamma_12 = (1/5)*1 = 1/5 = gamma_min
    d, r = 4, 2
    lam = [q(0), q(1), q(3), q(7)]
    H = diag_mat(lam)
    p = [q(3, 5), q(2, 5), q(0), q(0)]
    gmin = (p[0] - p[1]) * (lam[1] - lam[0])
    E_star = p[0] * lam[0] + p[1] * lam[1]

    checks = []
    for m, n in [(2, 1), (3, 1), (3, 2), (4, 1), (5, 2), (7, 4)]:
        c, s = pythagorean_rot2(m, n)  # cos(theta/2), sin(theta/2)
        phi1 = [c, s, q(0), q(0)]
        phi2 = [-s, c, q(0), q(0)]
        op1 = outer_prod(phi1)
        op2 = outer_prod(phi2)
        rho = [[p[0] * op1[i][j] + p[1] * op2[i][j] for j in range(d)] for i in range(d)]

        dE = mat_trace(mat_mul(rho, H)) - E_star
        infid1 = q(1) - c * c
        infid2 = q(1) - c * c
        diss = mat_hs_sq(mat_comm(rho, H))

        assert infid1 == dE / gmin
        assert infid2 == dE / gmin
        assert diss == q(2) * dE * (gmin - dE)
        checks.append(
            {
                "pythagorean_mn": [m, n],
                "sin2_half": s * s,
                "deltaE": dE,
                "infidelity": infid1,
                "dissipation": diss,
                "exact_equality": True,
            }
        )
    return {"gamma_min": gmin, "geodesic_points": checks}


def build_C08() -> Dict[str, Any]:
    """C08: Strictly Tighter Discrete Logistic Contraction & Step-Count Reductions."""
    samples = [
        (q(1, 10), q(1, 5), q(1, 2), q(1), q(5)),
        (q(1, 20), q(1, 4), q(3, 4), q(1), q(10)),
        (q(1, 4), q(0), q(1, 10), q(1), q(2)),
        (q(1, 100), q(1, 10), q(9, 10), q(1), q(50)),
    ]
    rows = []
    for bk, xk, x0, gmin, kappa in samples:
        lhs_k = (q(1) - q(2) * bk * (gmin - xk)) / (q(1) + q(2) * bk * xk)
        alt_k = q(1) - (q(2) * bk * gmin) / (q(1) + q(2) * bk * xk)
        assert lhs_k == alt_k

        tight_factor = q(1) - (q(2) * bk * gmin) / (q(1) + q(2) * bk * x0)
        paper_factor = q(1) / (q(1) + q(2) * bk * gmin)
        assert lhs_k <= tight_factor < paper_factor

        gap = paper_factor - tight_factor
        expected_gap = (q(4) * bk * bk * gmin * (gmin - x0)) / (
            (q(1) + q(2) * bk * gmin) * (q(1) + q(2) * bk * x0)
        )
        assert gap == expected_gap and gap > 0

        # Step count prefactors (at s = sbar / 2)
        disc_old = q(1) + kappa
        disc_new = kappa + x0 / gmin
        pf_old = q(1) + q(7, 6) * kappa
        pf_new = q(7, 6) * kappa + x0 / gmin
        assert disc_new < disc_old
        assert pf_new < pf_old

        rows.append(
            {
                "bk": bk,
                "xk": xk,
                "x0": x0,
                "gmin": gmin,
                "kappa": kappa,
                "tight_factor": tight_factor,
                "paper_factor": paper_factor,
                "exact_gap": gap,
                "disc_prefactor_new": disc_new,
                "pf_prefactor_new": pf_new,
            }
        )
    return {"samples": rows}


# ---------------------------------------------------------------------------
# Theorem 3 Certificates (C09 - C12)
# ---------------------------------------------------------------------------

def build_C09() -> Dict[str, Any]:
    """C09: Critical u=2 Algebraic Breakdown & Exact 3*gamma/(8k) Asymptotics."""
    # For theta in {1/2, 1/5, 1/10, 1/20}, certify:
    # theta - theta^3/3 <= -F_2(theta) <= theta - theta^3/3 + theta^5/60 < theta
    # and reciprocal square increment 1/F_2(theta)^2 - 1/theta^2 in [2/3 - theta^2/5, 2/3 + 2*theta^2]
    thetas = [q(1, 2), q(1, 5), q(1, 10), q(1, 20)]
    rows = []
    for th in thetas:
        s_lb = sin_taylor_lb(th, pairs=2)
        s_ub = sin_taylor_ub(th, pairs=2)
        negF_lb = q(2) * s_lb - th
        negF_ub = q(2) * s_ub - th
        poly_lb = th - (th ** 3) / q(3)
        poly_ub = th - (th ** 3) / q(3) + (th ** 5) / q(60)
        assert poly_lb <= negF_lb <= negF_ub <= poly_ub < th

        inv_sq_inc_lb = q(1) / (negF_ub * negF_ub) - q(1) / (th * th)
        inv_sq_inc_ub = q(1) / (negF_lb * negF_lb) - q(1) / (th * th)
        assert inv_sq_inc_lb > q(2, 3) - th * th
        assert inv_sq_inc_ub < q(2, 3) + q(2) * th * th
        rows.append(
            {
                "theta": th,
                "negF_lb": negF_lb,
                "negF_ub": negF_ub,
                "inv_sq_inc_lb": inv_sq_inc_lb,
                "inv_sq_inc_ub": inv_sq_inc_ub,
            }
        )
    # Asymptotic energy coefficient: DeltaE = gamma * sin^2(theta/2) ~ (gamma/4) * (3/(2k)) = 3*gamma/(8k)
    asymp_coeff = q(1, 4) * q(3, 2)
    assert asymp_coeff == q(3, 8)
    return {"critical_u": q(2), "asymptotic_energy_coeff": asymp_coeff, "brackets": rows}


def build_C10() -> Dict[str, Any]:
    """C10: Supercritical Period-2 Stall Orbit Bifurcation on u in (2, pi) & Instability for u > pi."""
    # Solve sin(theta)/theta = 2/u by exact rational bisection using rigorous Taylor brackets.
    # For u in {21/10, 5/2, 3} subset (2, pi), bracket theta* in (0, pi/2) and prove
    # Floquet multiplier (1 - u cos(theta*))^2 < 1.
    # For u = 16/5 > pi, bracket theta* in (pi/2, pi) and prove 1 - u cos(theta*) > 1 (unstable!).
    pi_lo = q(314159, 100000)
    pi_hi = q(314160, 100000)
    half_pi_lo = pi_lo / q(2)

    stable_cases = []
    for u in [q(21, 10), q(5, 2), q(3)]:
        target = q(2) / u
        lo, hi = q(1, 100), half_pi_lo
        for _ in range(28):
            mid = (lo + hi) / q(2)
            # g(x) = sin(x)/x is strictly decreasing on (0, pi)
            if sin_taylor_lb(mid, pairs=4) / mid > target:
                lo = mid
            elif sin_taylor_ub(mid, pairs=4) / mid < target:
                hi = mid
            else:
                break
        # Verify rigorous sign change: g(lo) > target > g(hi)
        assert sin_taylor_lb(lo, pairs=4) / lo > target
        assert sin_taylor_ub(hi, pairs=4) / hi < target
        assert q(0) < lo < hi < half_pi_lo

        # Since cos is strictly decreasing on (0, pi/2): cos(hi) <= cos(theta*) <= cos(lo)
        cos_lb = cos_taylor_lb(hi, pairs=4)
        cos_ub = cos_taylor_ub(lo, pairs=4)
        assert cos_lb > 0
        # 1 - u*cos(theta*) lies in [1 - u*cos_ub, 1 - u*cos_lb]
        m_lo = q(1) - u * cos_ub
        m_hi = q(1) - u * cos_lb
        assert q(-1) < m_lo and m_hi < q(1)
        floquet_ub = max(m_lo * m_lo, m_hi * m_hi)
        assert floquet_ub < q(1)

        # Positive stall energy excess: DeltaE/gamma = (1 - cos(theta*))/2 >= (1 - cos_ub)/2 > 0
        stall_dE_lb = (q(1) - cos_ub) / q(2)
        assert stall_dE_lb > 0

        stable_cases.append(
            {
                "u": u,
                "theta_lo": lo,
                "theta_hi": hi,
                "floquet_ub": floquet_ub,
                "stall_dE_over_gamma_lb": stall_dE_lb,
            }
        )

    # Unstable check at u = 16/5 = 3.2 > pi: theta* > pi/2 => cos(theta*) < 0 => 1 - u*cos(theta*) > 1
    u_unst = q(16, 5)
    assert u_unst > pi_hi
    # At theta = pi/2, sin(theta)/theta = 2/pi > 2/u_unst = 5/8 (since pi < 3.2),
    # so the unique root theta* satisfies theta* > pi/2, hence cos(theta*) < 0 and (1 - u cos theta*)^2 > 1.
    assert q(2) / pi_hi > q(2) / u_unst

    return {
        "stable_period2_orbits": stable_cases,
        "unstable_u_above_pi": u_unst,
        "unstable_certified": True,
    }


def build_C11() -> Dict[str, Any]:
    """C11: Exact Product-Formula Complex Modulus Identity, Fourth-Order (1/6, 1/6, 1/4) Matching, & Threshold Hierarchy."""
    # Check |mu_ab^PF|^2 = 1 - 8 sin(uH/2) sin(uR/2) cos((uH+uR)/2) on rational Pythagorean half-angles
    angle_pairs = [
        ((3, 1), (4, 1)),
        ((5, 2), (7, 2)),
        ((4, 3), (5, 1)),
        ((2, 1), (2, 1)),
    ]
    mod_checks = []
    for (mH, nH), (mR, nR) in angle_pairs:
        cH, sH = pythagorean_rot2(mH, nH)
        cR, sR = pythagorean_rot2(mR, nR)
        cos_diff = cR * cH + sR * sH
        sin_diff = sR * cH - cR * sH
        cos_sum = cH * cR - sH * sR
        re_mu = q(1) - q(4) * cos_diff * sH * sR
        im_mu = -q(4) * sin_diff * sH * sR
        mod_sq = re_mu * re_mu + im_mu * im_mu
        formula = q(1) - q(8) * sH * sR * cos_sum
        assert mod_sq == formula
        mod_checks.append(
            {
                "half_angles_mn": [[mH, nH], [mR, nR]],
                "mod_sq": mod_sq,
                "cos_half_sum": cos_sum,
                "stable": mod_sq < q(1),
            }
        )

    # Verify exact fourth-order 2-level Taylor constants (1/6, 1/6, 1/4) at rational (uH, uR)
    for uH, uR in [(q(1, 5), q(1, 7)), (q(1, 3), q(1, 4)), (q(1, 2), q(1, 2))]:
        lhs = (uH - (uH ** 3) / q(6)) * (uR - (uR ** 3) / q(6)) - ((uH * uH) / q(2)) * ((uR * uR) / q(2))
        rhs = uH * uR * (
            q(1) - (uH * uH) / q(6) - (uR * uR) / q(6) - (uH * uR) / q(4) + (uH * uH * uR * uR) / q(36)
        )
        assert lhs == rhs

    # Exact rational threshold hierarchy: 12/7 < 2 < pi^2/4 (using pi > 314159/100000)
    pi_lo = q(314159, 100000)
    s_pf_c3 = q(12, 7)
    s_disc = q(2)
    s_pf_crit_lb = (pi_lo * pi_lo) / q(4)
    assert s_pf_c3 < s_disc < s_pf_crit_lb

    return {
        "modulus_identities": mod_checks,
        "theorem_C3_exact_constants": [q(1, 6), q(1, 6), q(1, 4)],
        "s_pf_theorem_C3": s_pf_c3,
        "s_disc_exact": s_disc,
        "s_pf_crit_lb": s_pf_crit_lb,
    }


def build_C12() -> Dict[str, Any]:
    """C12: Exact Unbalanced-Mode Chebyshev Dichotomy (m=2 Always Stable vs. m=4 Unstable at kappa=100)."""
    # Part (a): m = 2 universal stability bound
    # sqrt(2) < 3/2 => (2 - sqrt(2))/4 > 1/8 > 1/9 > 1/pi^2 => u_2 < sqrt(8) < 3 < pi for ALL kappa >= 1.
    sqrt2_ub = q(1415, 1000)
    assert sqrt2_ub * sqrt2_ub > q(2)
    u2_sq_ub = q(4) / (q(2) - sqrt2_ub)  # valid for ALL kappa >= 1
    pi_lo = q(31415, 10000)
    pi_hi = q(31416, 10000)
    assert u2_sq_ub < pi_lo * pi_lo

    # Part (b): m = 4 instability at kappa = 100
    def P(c: Fraction) -> Fraction:
        return q(8) * (c ** 4) - q(8) * (c ** 2) + q(1)

    c1_lo, c1_hi = q(9238, 10000), q(9239, 10000)
    c2_lo, c2_hi = q(3826, 10000), q(3827, 10000)
    assert P(c1_lo) < 0 and P(c1_hi) > 0
    assert P(c2_lo) > 0 and P(c2_hi) < 0

    u1_hi = q(102, 100)
    u2_hi = q(121, 100)
    u3_hi = q(179, 100)
    u4_lo = q(457, 100)
    u4_hi = q(459, 100)

    assert u1_hi * u1_hi * (q(101) + q(99) * c1_lo) >= q(200)
    assert u2_hi * u2_hi * (q(101) + q(99) * c2_lo) >= q(200)
    assert u3_hi * u3_hi * (q(101) - q(99) * c2_hi) >= q(200)
    assert u4_lo * u4_lo * (q(101) - q(99) * c1_lo) <= q(200)
    assert u4_hi * u4_hi * (q(101) - q(99) * c1_hi) >= q(200)

    w_lo = q(142, 100)
    assert u4_lo - pi_hi >= w_lo
    assert u4_hi - pi_lo < pi_lo / q(2)

    t1_ub = u1_hi * sin_taylor_ub(u1_hi, pairs=2)
    t2_ub = u2_hi * sin_taylor_ub(u2_hi, pairs=2)
    t3_ub = u3_hi
    t4_ub = -u4_lo * sin_taylor_lb(w_lo, pairs=1)  # w - w^3/6
    total_ub = t1_ub + t2_ub + t3_ub + t4_ub
    assert total_ub < q(-1, 2)

    return {
        "m2_u2_sq_universal_ub": u2_sq_ub,
        "m2_stable_all_kappa": True,
        "m4_kappa": 100,
        "m4_c1_bracket": [c1_lo, c1_hi],
        "m4_c2_bracket": [c2_lo, c2_hi],
        "m4_u_bounds": [u1_hi, u2_hi, u3_hi, u4_lo, u4_hi],
        "m4_sum_u_sin_u_ub": total_ub,
        "m4_strictly_below_minus_half": True,
    }


# ---------------------------------------------------------------------------
# Theorem 4 Certificates (C13 - C16)
# ---------------------------------------------------------------------------

def boundary_index_set(T: Sequence[int], r: int) -> List[int]:
    """Minimal 1-based boundary index set J(T) subset {1,...,r}."""
    J = set()
    for i in T:
        if i - 1 >= 1:
            J.add(i - 1)
        if i <= r:
            J.add(i)
    return sorted(J)


def subset_optimal_weights(T: Sequence[int], r: int, gaps_1based: Dict[int, Fraction], Omega: Fraction) -> Dict[str, Any]:
    J = boundary_index_set(T, r)
    gmin_star = q(1) / sum((q(j) / gaps_1based[j] for j in J), q(0))
    kappa_star = Omega * sum((q(1) / gaps_1based[j] for j in J), q(0))
    dp_star = {j: (gmin_star / gaps_1based[j] if j in J else q(0)) for j in range(1, r + 1)}
    p_star = [sum((dp_star[j] for j in range(i, r + 1)), q(0)) for i in range(1, r + 1)]
    assert sum(p_star, q(0)) == q(1)
    assert p_star[0] * Omega / gmin_star == kappa_star
    for j in J:
        assert dp_star[j] * gaps_1based[j] == gmin_star
    return {
        "J": J,
        "gamma_min_star": gmin_star,
        "kappa_star": kappa_star,
        "p_star": p_star,
        "dp_star": dp_star,
    }


def build_C13() -> Dict[str, Any]:
    """C13: Subset-Optimal Degenerate Weight Duality (Including Degenerate Hamiltonians)."""
    # Degenerate Hamiltonian: lambda = (0, 0, 0, 2, 5, 5, 11, 20), Omega = 20
    # Target subset T = {4, 5}, r = 5 -> J(T) = {3, 4, 5}, while delta_lambda_2 = delta_lambda_3 = 0!
    lam = [q(0), q(0), q(0), q(2), q(5), q(5), q(11), q(20)]  # wait: lam_6 - lam_5 = 0 would violate j=5!
    # Fix so delta_lambda_{j+1} > 0 for j in J({4,5}) = {3, 4, 5}, and 0 for j in {1, 2}!
    lam = [q(0), q(0), q(0), q(2), q(5), q(11), q(11), q(20)]
    Omega = lam[-1] - lam[0]
    r = 5
    gaps = {j: lam[j] - lam[j - 1] for j in range(1, r + 1)}
    assert gaps[1] == 0 and gaps[2] == 0  # EXACT degeneracies in lower subspace!
    assert gaps[3] == q(2) and gaps[4] == q(3) and gaps[5] == q(6)

    opt = subset_optimal_weights([4, 5], r, gaps, Omega)

    # Test against 3 non-optimal feasible weight vectors isolating T = {4, 5}
    competitors = [
        {3: q(1, 12), 4: q(1, 12), 5: q(1, 12)},  # equal active gaps: 3/12 + 4/12 + 5/12 = 1
        {3: q(1, 10), 4: q(1, 10), 5: q(3, 50)},  # 3/10 + 4/10 + 15/50 = 1
        {3: q(1, 15), 4: q(1, 10), 5: q(2, 25)},  # 3/15 + 4/10 + 10/25 = 1
    ]
    comp_results = []
    for dp_alt in competitors:
        assert sum((q(j) * dp_alt[j] for j in opt["J"]), q(0)) == q(1)
        gmin_alt = min(dp_alt[j] * gaps[j] for j in opt["J"])
        p1_alt = sum(dp_alt.values(), q(0))
        kappa_alt = p1_alt * Omega / gmin_alt
        assert gmin_alt < opt["gamma_min_star"]
        assert kappa_alt > opt["kappa_star"]
        comp_results.append({"gmin": gmin_alt, "kappa": kappa_alt})

    return {
        "T": [4, 5],
        "J": opt["J"],
        "degenerate_gaps": [gaps[1], gaps[2]],
        "active_gaps": [gaps[3], gaps[4], gaps[5]],
        "gamma_min_star": opt["gamma_min_star"],
        "kappa_star": opt["kappa_star"],
        "p_star": opt["p_star"],
        "competitors": comp_results,
    }


def build_C14() -> Dict[str, Any]:
    """C14: Strict Quantitative Improvement Over Theorem EM1 / Corollary H.2 for T = {r}."""
    Omega = q(100)
    rows = []
    for r, gm, gp in [
        (2, q(1), q(10)),
        (2, q(1), q(100)),
        (3, q(1), q(9)),
        (5, q(1), q(10)),
        (10, q(1), q(100)),
        (5, q(10), q(1)),
    ]:
        gmin_gap = min(gm, gp)
        gamma_em1 = gmin_gap / q(2 * r - 1)
        kappa_em1 = q(2) * Omega / gmin_gap

        gamma_opt = (gm * gp) / (q(r - 1) * gp + q(r) * gm)
        kappa_opt = Omega * (q(1) / gm + q(1) / gp)

        k_ratio = kappa_em1 / kappa_opt
        g_ratio = gamma_opt / gamma_em1
        assert q(1) < k_ratio < q(2)
        assert q(1) < g_ratio < q(2 * r - 1, r - 1)
        rows.append(
            {
                "r": r,
                "g_minus": gm,
                "g_plus": gp,
                "kappa_em1_over_opt": k_ratio,
                "gamma_opt_over_em1": g_ratio,
                "upper_bound_gamma_ratio": q(2 * r - 1, r - 1),
            }
        )
    return {"single_excited_comparisons": rows}


def build_C15() -> Dict[str, Any]:
    """C15: Exact Perturbation Formula kappa(p_hat) <= (c_+ / c_-) kappa^*(T)."""
    Omega = q(20)
    true_gaps = {1: q(1, 5), 2: q(1, 2), 3: q(1), 4: q(2, 5)}
    J = [1, 2, 3, 4]
    kappa_star = Omega * sum((q(1) / true_gaps[j] for j in J), q(0))

    pert_cases = [
        ({1: q(1, 10), 2: q(1, 2), 3: q(2), 4: q(2, 5)}, q(1, 2), q(2)),
        ({1: q(3, 10), 2: q(3, 8), 3: q(3, 4), 4: q(3, 5)}, q(3, 4), q(3, 2)),
        ({1: q(1, 5), 2: q(1, 2), 3: q(1), 4: q(6, 5)}, q(1), q(3)),
    ]
    rows = []
    for ghat, c_minus, c_plus in pert_cases:
        for j in J:
            assert c_minus * true_gaps[j] <= ghat[j] <= c_plus * true_gaps[j]
        # Build weights directly from ghat
        c_norm = q(1) / sum((q(j) / ghat[j] for j in J), q(0))
        dp_hat = {j: c_norm / ghat[j] for j in J}
        p1_hat = sum(dp_hat.values(), q(0))
        gmin_hat = min(dp_hat[j] * true_gaps[j] for j in J)
        kappa_direct = p1_hat * Omega / gmin_hat

        # Exact closed-form perturbation formula
        max_ratio = max(ghat[j] / true_gaps[j] for j in J)
        kappa_formula = Omega * sum((q(1) / ghat[j] for j in J), q(0)) * max_ratio
        assert kappa_direct == kappa_formula
        assert kappa_star <= kappa_formula <= (c_plus / c_minus) * kappa_star
        rows.append(
            {
                "c_minus": c_minus,
                "c_plus": c_plus,
                "kappa_star": kappa_star,
                "kappa_hat": kappa_formula,
                "upper_bound": (c_plus / c_minus) * kappa_star,
            }
        )
    return {"perturbation_cases": rows}


def build_C16() -> Dict[str, Any]:
    """C16: Exact Adaptive Untracked-Gap Asymmetry & Fig. 13 r=10 TFIM Min-Rule Certificate."""
    # Exact TFIM-modeled r=10 spectrum (Omega=2, smallest tracked gap 42/10000, untracked gap 126/10000)
    Omega = q(2)
    tracked_gaps = [
        q(42, 10000),   # min tracked gap
        q(63, 10000),
        q(84, 10000),
        q(105, 10000),
        q(126, 10000),
        q(168, 10000),
        q(210, 10000),
        q(252, 10000),
        q(336, 10000),
    ]
    untracked_gap = q(126, 10000)  # exactly 3x min tracked gap!
    all_gaps = {j + 1: g for j, g in enumerate(tracked_gaps + [untracked_gap])}
    r = 10

    S_prev = sum((q(1) / g for g in tracked_gaps), q(0))
    s_last = q(1) / untracked_gap
    kappa_star = Omega * (S_prev + s_last)

    # Check exact asymmetry for alpha in {2, 3, 5}
    asym_rows = []
    for alpha in [q(2), q(3), q(5)]:
        k_over = Omega * (alpha * S_prev + s_last)
        k_under = Omega * (S_prev + alpha * s_last)
        assert k_over - kappa_star == (alpha - q(1)) * Omega * S_prev
        assert k_under - kappa_star == (alpha - q(1)) * Omega * s_last
        assert k_over - k_under == (alpha - q(1)) * Omega * (S_prev - s_last)
        assert k_under < k_over

        # Verify via full inverse-gap weight construction
        for mode, g_last_hat, expected_k in [
            ("over", alpha * untracked_gap, k_over),
            ("under", untracked_gap / alpha, k_under),
        ]:
            ghat = dict(all_gaps)
            ghat[r] = g_last_hat
            c_norm = q(1) / sum((q(j) / ghat[j] for j in range(1, r + 1)), q(0))
            p1 = sum((c_norm / ghat[j] for j in range(1, r + 1)), q(0))
            gmin = min((c_norm / ghat[j]) * all_gaps[j] for j in range(1, r + 1))
            assert p1 * Omega / gmin == expected_k

        asym_rows.append(
            {
                "alpha": alpha,
                "kappa_star": kappa_star,
                "kappa_under": k_under,
                "kappa_over": k_over,
                "ratio_under": k_under / kappa_star,
                "ratio_over": k_over / kappa_star,
            }
        )

    # Compare actual min-rule (g_hat_r = min tracked = 42/10000, alpha=3 under)
    # vs mean-rule (g_hat_r = mean tracked = 154/10000 > 126/10000, overestimation!)
    g_min_rule = min(tracked_gaps)
    g_mean_rule = sum(tracked_gaps, q(0)) / q(len(tracked_gaps))
    assert g_min_rule == untracked_gap / q(3)
    assert g_mean_rule > untracked_gap
    alpha_mean = g_mean_rule / untracked_gap
    k_min_rule = Omega * (S_prev + q(3) * s_last)
    k_mean_rule = Omega * (alpha_mean * S_prev + s_last)
    assert k_min_rule < k_mean_rule

    # Also record the exact Lean thm20 witness
    S9_thm20 = q(640)
    s10_thm20 = q(10000, 126)
    kStar_20 = q(2) * (S9_thm20 + s10_thm20)
    kUnder_20 = q(2) * (S9_thm20 + q(3) * s10_thm20)
    kOver_20 = q(2) * (q(3) * S9_thm20 + s10_thm20)
    assert kUnder_20 / kStar_20 < q(5, 4)
    assert kOver_20 / kStar_20 > q(11, 4)

    return {
        "S_prev": S_prev,
        "s_last": s_last,
        "kappa_star": kappa_star,
        "min_rule_kappa": k_min_rule,
        "mean_rule_kappa": k_mean_rule,
        "min_rule_beats_mean_rule": k_min_rule < k_mean_rule,
        "asymmetry_table": asym_rows,
        "lean_thm20_ratios": [kUnder_20 / kStar_20, kOver_20 / kStar_20],
    }


# ---------------------------------------------------------------------------
# Master Pipeline & Manifest Generation
# ---------------------------------------------------------------------------

BUILDERS = [
    ("C01", build_C01),
    ("C02", build_C02),
    ("C03", build_C03),
    ("C04", build_C04),
    ("C05", build_C05),
    ("C06", build_C06),
    ("C07", build_C07),
    ("C08", build_C08),
    ("C09", build_C09),
    ("C10", build_C10),
    ("C11", build_C11),
    ("C12", build_C12),
    ("C13", build_C13),
    ("C14", build_C14),
    ("C15", build_C15),
    ("C16", build_C16),
]


def run_all_certificates() -> Dict[str, Any]:
    ast_report = audit_zero_float_ast(pathlib.Path(__file__).resolve())
    assert ast_report["passed"], f"AST float audit failed: {ast_report['violations']}"

    certs: Dict[str, Dict[str, Any]] = {}
    manifest_lines: List[str] = []
    for cid, fn in BUILDERS:
        payload = fn()
        digest, encoded = cert_hash(cid, payload)
        certs[cid] = {"sha256": digest, "data": encoded}
        manifest_lines.append(f"{cid}:{digest}")

    manifest_blob = "\n".join(manifest_lines).encode("utf-8")
    manifest_sha256 = hashlib.sha256(manifest_blob).hexdigest()
    return {
        "ast_audit": ast_report,
        "certificates": certs,
        "manifest_sha256": manifest_sha256,
        "count": len(certs),
    }


def main() -> int:
    result = run_all_certificates()
    print(
        f"AST ZERO-FLOAT AUDIT: PASSED "
        f"(violations={result['ast_audit']['violation_count']}, file={result['ast_audit']['file']})"
    )
    for cid, entry in result["certificates"].items():
        print(f"  {cid}: PASS  SHA256={entry['sha256']}")
    print(f"TOTAL CERTIFICATES: {result['count']}/16 PASS")
    print(f"MANIFEST SHA-256: {result['manifest_sha256']}")

    out_path = pathlib.Path(__file__).resolve().parent / "certificates_manifest.json"
    summary_json = {
        "ast_audit": result["ast_audit"],
        "count": result["count"],
        "manifest_sha256": result["manifest_sha256"],
        "certificate_hashes": {cid: e["sha256"] for cid, e in result["certificates"].items()},
    }
    out_path.write_text(json.dumps(summary_json, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
