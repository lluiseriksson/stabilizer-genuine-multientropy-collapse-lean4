#!/usr/bin/env python3
"""
Adversarial numerical, direct Hilbert-space tensor-contraction, and bosonic-Gaussian
verification suite (pytest -q -W error) for:
  Characteristic Phase Diagram of Stabilizer Genuine Multi-Entropy Collapse
  (Lluis Eriksson, 2026)
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

import numpy as np
import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import verify_zero_float as vzf


def build_graph_statevector(A: list[list[int]], p: int) -> np.ndarray:
    """Direct Hilbert-space statevector |G> in C^{p^N} with NO F_p rank shortcuts."""
    N = len(A)
    omega = np.exp(2j * np.pi / p)
    dim = p ** N
    psi = np.zeros(dim, dtype=np.complex128)
    for idx, bits in enumerate(product(range(p), repeat=N)):
        phase = 0
        for u in range(N):
            for w in range(u + 1, N):
                if A[u][w]:
                    phase = (phase + A[u][w] * bits[u] * bits[w]) % p
        psi[idx] = omega ** phase
    psi /= np.sqrt(dim)
    return psi


def direct_Z_statevector(psi: np.ndarray, parties: list[int], p: int, q: int, n: int) -> complex:
    """Direct Hilbert-space replica contraction Z_n^(q) = Tr(rho^{otimes M} Pi) without F_p rank shortcuts."""
    N = len(parties)
    order = []
    party_dims = []
    for k in range(q):
        idxs = [u for u in range(N) if parties[u] == k]
        order.extend(idxs)
        party_dims.append(p ** len(idxs))
    psi_t = psi.reshape((p,) * N).transpose(order).reshape(party_dims)

    if q == 2:
        mat = psi_t.reshape(party_dims[0], party_dims[1])
        rho0 = mat @ mat.conj().T
        return complex(np.trace(np.linalg.matrix_power(rho0, n)))
    if q == 3 and n == 2:
        G = np.einsum("abc,xyc->abxy", psi_t, psi_t.conj())
        L = np.einsum("ijkm,knil->jmln", G, G)
        return complex(np.einsum("abcd,badc->", L, L))
    if q == 3 and n == 3:
        _, dB, _ = party_dims
        G = np.einsum("abc,xyc->abxy", psi_t, psi_t.conj())
        R = np.einsum("iujx,jvky,kwiz->uvwxyz", G, G, G).reshape(dB ** 3, dB ** 3)
        return complex(np.trace(R @ R @ R))
    if q == 4 and n == 2:
        # M = 8 copies on {0,1}^3: party 3 is id (trace out party 3 inside each copy -> rho_{ABC})!
        # Contract along a (r1) first inside each fixed (r2, r3) slice -> 4 tensors of shape (b0,b0',c0,c0',b1,b1',c1,c1')!
        # Specifically: G[a, b, c; a', b', c'] = sum_d psi[a,b,c,d] psi^*[a',b',c',d].
        # For fixed (r2, r3), copies (0,r2,r3) and (1,r2,r3) have a swapped:
        #   H[b0, c0, b0', c0'; b1, c1, b1', c1'] = sum_{a0, a1} G[a0,b0,c0, a1,b0',c0'] G[a1,b1,c1, a0,b1',c1']
        # Then along r2 (swapping b between (r2=0) and (r2=1) at fixed r3):
        #   K[c00, c00', c10, c10'; c01, c01', c11, c11'] = sum_{b00,b01,b10,b11}
        #     H[b00,c00,b01,c00', b10,c10,b11,c10'] * H[b01,c01,b00,c01', b11,c11,b10,c11']
        # Finally swap c between r3=0 and r3=1!
        G = np.einsum("abcd,xyzd->abcxyz", psi_t, psi_t.conj())
        # Pair (0, r2, r3) and (1, r2, r3):
        H = np.einsum("ibcjmn,jklipq->bcmnklpq", G, G)
        # H has indices (b0, c0, b0', c0', b1, c1, b1', c1')
        # Pair r2=0 and r2=1: H0 = H[b0, c0, b0', c0', b1, c1, b1', c1'], H1 = H[b0', e0, b0, e0', b1', e1, b1, e1']
        # Letters: b0=a, b0'=b, b1=c, b1'=d; c0=e, c0'=f, c1=g, c1'=h; e0=i, e0'=j, e1=k, e1'=l
        K = np.einsum("aebfcgdh,biajdkcl->efghijkl", H, H)
        # Now swap c between r3=0 and r3=1:
        # In r3=0: ket c=(e,g,i,k), bra c'=(f,h,j,l); in r3=1: ket c=(f,h,j,l), bra c'=(e,g,i,k)!
        return complex(np.einsum("efghijkl,fehgjilk->", K, K))
    raise ValueError("Unsupported (q, n) for direct tensor contraction")


# =============================================================================
# 1. Direct Hilbert-space tensor contraction vs exact F_p rank (NO shortcuts!)
# =============================================================================

@pytest.mark.parametrize("p,A,pts", [
    (2, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0, 1, 2]),
    (2, [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]], [0, 1, 2, 0]),
    (2, [[0, 1, 1, 1], [1, 0, 1, 0], [1, 1, 0, 1], [1, 0, 1, 0]], [0, 1, 2, 1]),
    (3, [[0, 1, 1], [1, 0, 1], [1, 1, 0]], [0, 1, 2]),
    (3, [[0, 1, 2], [1, 0, 1], [2, 1, 0]], [0, 1, 2]),
])
def test_direct_tensor_contraction_q3_n2_and_n3(p: int, A: list[list[int]], pts: list[int]) -> None:
    psi = build_graph_statevector(A, p)
    for n in (2, 3):
        z_direct = direct_Z_statevector(psi, pts, p, 3, n)
        rk = vzf.fp_rank_sparse(A, pts, p, 3, n)
        z_formula = p ** (-rk / 2.0)
        assert abs(z_direct.imag) < 1e-12
        assert abs(z_direct.real - z_formula) < 1e-12


def test_direct_tensor_contraction_q4_n2_non_css_k4_and_c4() -> None:
    """Direct 8-copy Hilbert-space contraction at q=4, n=2 on K_4 (cubic Hermitian phase!) and C_4."""
    H_gate = np.array([[1, 1], [1, -1]], dtype=np.complex128) / np.sqrt(2.0)
    S_gate = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    U4 = np.kron(np.kron(H_gate @ S_gate, S_gate), np.kron(H_gate, S_gate @ H_gate))
    for A in [
        [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]],  # K_4 (cubic phi!)
        [[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0]],  # C_4
    ]:
        psi = build_graph_statevector(A, 2)
        z_direct = direct_Z_statevector(psi, [0, 1, 2, 3], 2, 4, 2)
        z_lc = direct_Z_statevector(U4 @ psi, [0, 1, 2, 3], 2, 4, 2)
        rk, sgn = vzf.replica_gauss_sum_f2(A, [0, 1, 2, 3], 4, 2)
        assert sgn == 1
        z_formula = 2.0 ** (-rk / 2.0)
        assert abs(z_direct.imag) < 1e-12
        assert abs(z_direct.real - z_formula) < 1e-12
        assert abs(z_lc - z_direct) < 1e-12
        # Also verify direct product of all 7 bipartition purities!
        prod_pur = 1.0
        for mask in range(1, 8):
            X = [0] + [j for j in range(1, 4) if not ((mask >> (j - 1)) & 1)]
            Xc = [j for j in range(1, 4) if ((mask >> (j - 1)) & 1)]
            pmap = {x: 0 for x in X} | {x: 1 for x in Xc}
            pur = direct_Z_statevector(psi, [pmap[i] for i in range(4)], 2, 2, 2)
            prod_pur *= pur.real
        assert abs(z_direct.real - prod_pur) < 1e-12


def test_local_clifford_invariance_non_css_direct_contraction() -> None:
    """Apply random local Clifford unitaries (H, S, X, Z) creating complex Y-type stabilizer states."""
    H_gate = np.array([[1, 1], [1, -1]], dtype=np.complex128) / np.sqrt(2.0)
    S_gate = np.array([[1, 0], [0, 1j]], dtype=np.complex128)
    X_gate = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    A = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    psi = build_graph_statevector(A, 2)
    U = np.kron(np.kron(H_gate @ S_gate, S_gate @ X_gate), np.kron(H_gate, S_gate @ H_gate))
    psi_lc = U @ psi
    for n in (2, 3):
        z_orig = direct_Z_statevector(psi, [0, 0, 1, 2], 2, 3, n)
        z_lc = direct_Z_statevector(psi_lc, [0, 0, 1, 2], 2, 3, n)
        assert abs(z_orig - z_lc) < 1e-12
        rk = vzf.fp_rank_sparse(A, [0, 0, 1, 2], 2, 3, n)
        assert abs(z_lc.real - (2.0 ** (-rk / 2.0))) < 1e-12


# =============================================================================
# 2. Direct Bosonic Gaussian Verification of Corrected Eq. (37) at q=5, n=4!
# =============================================================================

def gaussian_S_n_q(Z: np.ndarray, party_slices: list[list[int]], n: int) -> float:
    """Exact q-party Renyi-n multi-entropy of a pure bosonic Gaussian state psi(x) ~ exp(-1/2 x^T Z x).

    Derivation of Eq. (17) of Camargo-Iizuka-Nishida (arXiv:2612.15680v1):
    For psi(x) = (det(R)/pi^N)^{1/4} exp(-1/2 x^T Z x) with Z = R + i J (R = Re Z > 0, J = Im Z real symmetric),
    the replica partition function Z_n^(q) = Tr(rho^{otimes M} prod_k pi_k) integrates over x^{(r)} in R^N
    (r in Z_n^{q-1}) with quadratic form (1/2) sum_r [x^{(r)T} Z x^{(r)} + (Tx)^{(r)T} conj(Z) (Tx)^{(r)}].
    Fourier-transforming over Z_n^{q-1} diagonalizes T on character chi = (w_1,...,w_{q-1},0) as
    D_chi = diag(u) with u_a = exp(2 pi i w_{P(a)} / n), yielding the Hermitian block
    H(chi) = (1/2)(Z + D_chi^dagger conj(Z) D_chi) = (1/2)(Z + (conj(u) u^T) * conj(Z)).
    Evaluating the Gaussian integral gives Z_n^(q) = prod_chi (det R / det H(chi))^{1/2}, hence
    S_n^(q) = [1 / (2 (n - 1) n^{q-2})] sum_chi log(det H(chi) / det R).
    """
    q = len(party_slices)
    N = Z.shape[0]
    R = Z.real
    sign_R, logdet_R = np.linalg.slogdet(R)
    assert sign_R > 0
    zeta = np.exp(2j * np.pi / n)
    pows = [zeta ** k for k in range(n)]
    total_log = 0.0
    for w_prefix in product(range(n), repeat=q - 1):
        w = w_prefix + (0,)
        u = np.ones(N, dtype=np.complex128)
        for k, sl in enumerate(party_slices):
            u[sl] = pows[w[k]]
        H = 0.5 * (Z + np.outer(u.conj(), u) * Z.conj())
        _, logdet_H = np.linalg.slogdet(H)
        total_log += logdet_H - logdet_R
    return total_log / (2.0 * (n - 1) * (n ** (q - 2)))


def test_bosonic_gaussian_confirms_corrected_eq37_coefficients() -> None:
    rng = np.random.default_rng(20261217)
    for _ in range(5):
        N = 5
        A = rng.standard_normal((N, N))
        R = A.T @ A + 0.5 * np.eye(N)
        B = rng.standard_normal((N, N))
        J = 0.3 * (B + B.T)
        Z = R + 1j * J
        base = [[i] for i in range(5)]

        def mS(blocks):
            sl = [[x for x in blk] for blk in blocks]
            return gaussian_S_n_q(Z, sl, 4)

        S5 = gaussian_S_n_q(Z, base, 4)
        P2111 = sum(mS([pair] + [(x,) for x in range(5) if x not in pair]) for pair in combinations(range(5), 2))
        P311 = sum(mS([tri] + [(x,) for x in range(5) if x not in tri]) for tri in combinations(range(5), 3))
        P221 = sum(
            mS([(s,), (rem[0], rem[j]), tuple(x for x in rem if x not in (rem[0], rem[j]))])
            for s in range(5)
            for rem in [[x for x in range(5) if x != s]]
            for j in range(1, 4)
        )
        P41 = sum(mS([(s,), tuple(x for x in range(5) if x != s)]) for s in range(5))
        P32 = sum(mS([pair, tuple(x for x in range(5) if x not in pair)]) for pair in combinations(range(5), 2))

        res_corrected = S5 - 0.25 * P2111 + 0.125 * P311 + 0.0625 * P221 - (3.0 / 32.0) * P41 - (1.0 / 32.0) * P32
        res_swapped_typo = S5 - 0.25 * P2111 + 0.125 * P311 + 0.0625 * P221 - (1.0 / 32.0) * P41 - (3.0 / 32.0) * P32
        assert abs(res_corrected) < 1e-12
        assert abs(res_swapped_typo) > 1e-3


# =============================================================================
# 3. Randomized Stress Tests for Theorems 1, 2, 3, and 4
# =============================================================================

@pytest.mark.parametrize("p,q", [(2, 4), (2, 5), (3, 4), (5, 4)])
def test_random_graphs_coxeter_n2(p: int, q: int) -> None:
    rng = np.random.default_rng(100 * p + q)
    for _ in range(8):
        N = q + int(rng.integers(0, 3))
        A = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                v = int(rng.integers(0, p))
                A[i][j] = A[j][i] = v
        pts = [i % q for i in range(N)]
        sq = vzf.S_fp(A, pts, p, q, 2, certify_sign_f2=(p == 2))
        cut_sum = Fraction(0)
        for mask in range(1, 1 << (q - 1)):
            X = tuple([0] + [j for j in range(1, q) if not ((mask >> (j - 1)) & 1)])
            Xc = tuple([j for j in range(1, q) if ((mask >> (j - 1)) & 1)])
            cut_sum += vzf.merged_S_fp(A, pts, [X, Xc], p, 2, certify_sign_f2=(p == 2))
        assert sq == cut_sum * Fraction(1, 1 << (q - 2))


def test_random_qubit_graphs_semisimple_q4_n3_collapse_and_positivity() -> None:
    rng = np.random.default_rng(20260403)
    for _ in range(15):
        N = int(rng.integers(4, 8))
        A = [[0] * N for _ in range(N)]
        for i in range(N):
            for j in range(i + 1, N):
                v = int(rng.integers(0, 2))
                A[i][j] = A[j][i] = v
        pts = [i % 4 for i in range(N)]
        rk, sgn = vzf.replica_gauss_sum_f2(A, pts, 4, 3)
        assert sgn == 1
        s_char, ev = vzf.semisimple_S_via_chars_f4(A, pts, 4)
        assert ev and s_char == Fraction(rk, 36)
        t211 = sum(
            (vzf.merged_S_fp(A, pts, [(i, j), (k,), (l,)], 2, 3)
             for (i, j) in combinations(range(4), 2)
             for k, l in [tuple(x for x in range(4) if x not in (i, j))]),
            Fraction(0),
        )
        u = sum((vzf.merged_S_fp(A, pts, [(i,), tuple(x for x in range(4) if x != i)], 2, 3) for i in range(4)), Fraction(0))
        v = sum((vzf.merged_S_fp(A, pts, [(0, i), tuple(x for x in range(1, 4) if x != i)], 2, 3) for i in range(1, 4)), Fraction(0))
        assert s_char - Fraction(1, 3) * t211 + Fraction(2, 9) * u + Fraction(1, 9) * v == 0


def test_random_six_qubit_modular_violations_and_positivity() -> None:
    rng = np.random.default_rng(20260504)
    violations = 0
    for _ in range(25):
        A = [[0] * 6 for _ in range(6)]
        for i in range(6):
            for j in range(i + 1, 6):
                v = int(rng.integers(0, 2))
                A[i][j] = A[j][i] = v
        pts = [0, 1, 2, 3, 4, 0]
        _, sgn = vzf.replica_gauss_sum_f2(A, pts, 5, 4)
        assert sgn == 1
        vals = vzf.five_party_sums_f2(A, pts, 4)
        if vzf.delta_gauss_5_4(vals) != 0:
            violations += 1
    assert violations >= 3


def test_certificate_json_exists_and_matches_zero_float_and_div_ast() -> None:
    cert_path = Path(__file__).resolve().parent.parent / "certs" / "zero_float_certificate.json"
    assert cert_path.exists()
    data = json.loads(cert_path.read_text(encoding="utf-8"))
    assert data["ast_zero_float_and_div_signature"] == [0, 0, 0, 0, 0]
    assert data["module_4_exhaustive_5qubit_and_minimal_6qubit"]["five_qubit_isomorphism_classes_verified_all_51_partitions_sgn1"] == 34
    assert data["module_4_exhaustive_5qubit_and_minimal_6qubit"]["five_qubit_total_partitions_sgn1_certified"] == 1734
    assert data["module_4_exhaustive_5qubit_and_minimal_6qubit"]["c5_all_partitions_sgn1"] == 51
    assert data["module_4_exhaustive_5qubit_and_minimal_6qubit"]["P6_all_partitions_compared_vs_F5"] == 51
    assert data["module_4_exhaustive_5qubit_and_minimal_6qubit"]["six_state_exact_det"] == "25/512"
    assert data["module_5_same_prime_q6_impossibility_and_all_202_phi6"]["phi6_p2_q6_n4_all_partitions_compared"] == 202
    assert data["module_5_same_prime_q6_impossibility_and_all_202_phi6"]["phi6_p2_q6_n4_gaussian_anomaly"] == "1/640"
    assert data["module_5_same_prime_q6_impossibility_and_all_202_phi6"]["same_prime_p2_q6_n4_K6_dot"] == "11/64"
    assert data["module_5_same_prime_q6_impossibility_and_all_202_phi6"]["same_prime_p3_q6_n3_K6_dot"] == "376/135"
