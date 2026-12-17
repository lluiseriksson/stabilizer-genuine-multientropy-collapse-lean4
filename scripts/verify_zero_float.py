#!/usr/bin/env python3
"""
Zero-float exact rational/integer certificate verifier for:
  Characteristic Phase Diagram of Stabilizer Genuine Multi-Entropy Collapse
  (Lluis Eriksson, 2026)

Strictly zero-float: AST=(0, 0, 0, 0, 0) -- zero Float literals, zero float/complex calls,
zero floating-point library imports, zero Complex literals, and zero ast.Div (`/`)
true-division operators anywhere in this file. Every verification guard uses
unconditional check() raising RuntimeError so all checks remain active under
`python3 -O -W error`.
"""

from __future__ import annotations

import ast
import json
import sys
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# =============================================================================
# 0. Strict 5-tuple AST zero-float & zero-Div audit of this script itself
# =============================================================================

def audit_zero_float_ast(source_path: Path) -> tuple[int, int, int, int, int]:
    tree = ast.parse(source_path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    complex_lits = 0
    true_divs = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "decimal", "mpmath", "sympy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if isinstance(node.value, float):
                float_lits += 1
            elif isinstance(node.value, complex):
                complex_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            true_divs += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
    return (float_lits, float_calls, banned_imports, complex_lits, true_divs)


def frac_div(a: Fraction, b: Fraction) -> Fraction:
    check(b != 0, "Division by zero in frac_div")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


# =============================================================================
# Core Exact Linear Algebra over F_2, F_p, F_4, and Q
# =============================================================================

def replica_perms(q: int, n: int) -> list[list[int]]:
    coords = list(product(range(n), repeat=q - 1))
    idx = {c: i for i, c in enumerate(coords)}
    M = len(coords)
    perms: list[list[int]] = []
    for k in range(q - 1):
        p_arr = [0] * M
        for i, c in enumerate(coords):
            nc = list(c)
            nc[k] = (nc[k] + 1) % n
            p_arr[i] = idx[tuple(nc)]
        perms.append(p_arr)
    perms.append(list(range(M)))
    return perms


def f2_rank_bitsets(A: list[list[int]], parties: list[int], q: int, n: int) -> int:
    N = len(A)
    perms = replica_perms(q, n)
    M = n ** (q - 1)
    dim = M * N
    rows = [0] * dim
    for r in range(M):
        for u in range(N):
            for w in range(u + 1, N):
                if (A[u][w] & 1) == 0:
                    continue
                i1, j1 = r * N + u, r * N + w
                rows[i1] ^= (1 << j1)
                rows[j1] ^= (1 << i1)
                ru, rw = perms[parties[u]][r], perms[parties[w]][r]
                i2, j2 = ru * N + u, rw * N + w
                rows[i2] ^= (1 << j2)
                rows[j2] ^= (1 << i2)
    basis: dict[int, int] = {}
    for x in rows:
        while x:
            lsb = x & -x
            if lsb in basis:
                x ^= basis[lsb]
            else:
                basis[lsb] = x
                break
    return len(basis)


def symplectic_gauss_sum_f2(rows_in: list[int], c_bits_in: int, dim: int) -> tuple[int, int]:
    """
    Exact evaluation of sum_{x in F_2^dim} (-1)^{sum_{i<j} B_{ij} x_i x_j + sum_i c_i x_i}
    via symplectic Gram-Schmidt reduction.
    Returns (rank(B), sign) with sign in {-1, 0, +1}, exact sum = sign * 2^{dim - rank/2}.
    """
    rows = rows_in[:]
    c_bits = c_bits_in
    arf = 0
    active = (1 << dim) - 1
    pairs = 0
    for i in range(dim):
        if not ((active >> i) & 1):
            continue
        ri = rows[i] & active
        if ri == 0:
            continue
        j = (ri & -ri).bit_length() - 1
        active ^= (1 << i) | (1 << j)
        ai = rows[i] & active
        aj = rows[j] & active
        ci = (c_bits >> i) & 1
        cj = (c_bits >> j) & 1
        arf ^= (ci & cj)
        c_bits ^= (ai & aj)
        if cj:
            c_bits ^= ai
        if ci:
            c_bits ^= aj
        tmp = ai
        while tmp:
            b = tmp & -tmp
            rows[b.bit_length() - 1] ^= aj
            tmp ^= b
        tmp = aj
        while tmp:
            b = tmp & -tmp
            rows[b.bit_length() - 1] ^= ai
            tmp ^= b
        pairs += 1
    if (c_bits & active) != 0:
        return (2 * pairs, 0)
    return (2 * pairs, 1 if arf == 0 else -1)


def replica_gauss_sum_f2(A: list[list[int]], parties: list[int], q: int, n: int) -> tuple[int, int]:
    N = len(A)
    perms = replica_perms(q, n)
    M = n ** (q - 1)
    dim = M * N
    rows = [0] * dim
    for r in range(M):
        for u in range(N):
            for w in range(u + 1, N):
                if (A[u][w] & 1) == 0:
                    continue
                i1, j1 = r * N + u, r * N + w
                rows[i1] ^= (1 << j1)
                rows[j1] ^= (1 << i1)
                ru, rw = perms[parties[u]][r], perms[parties[w]][r]
                i2, j2 = ru * N + u, rw * N + w
                rows[i2] ^= (1 << j2)
                rows[j2] ^= (1 << i2)
    return symplectic_gauss_sum_f2(rows, 0, dim)


def fp_rank_sparse(A: list[list[int]], parties: list[int], p: int, q: int, n: int) -> int:
    if p == 2:
        return f2_rank_bitsets(A, parties, q, n)
    N = len(A)
    perms = replica_perms(q, n)
    M = n ** (q - 1)
    dim = M * N
    mat: dict[int, dict[int, int]] = {}
    for r in range(M):
        for u in range(N):
            for w in range(u + 1, N):
                a = A[u][w] % p
                if a == 0:
                    continue
                for (i, j, sgn) in [
                    (r * N + u, r * N + w, a),
                    (perms[parties[u]][r] * N + u, perms[parties[w]][r] * N + w, -a),
                ]:
                    ri = mat.setdefault(i, {})
                    nv = (ri.get(j, 0) + sgn) % p
                    if nv == 0:
                        ri.pop(j, None)
                    else:
                        ri[j] = nv
                    rj = mat.setdefault(j, {})
                    nv2 = (rj.get(i, 0) + sgn) % p
                    if nv2 == 0:
                        rj.pop(i, None)
                    else:
                        rj[i] = nv2
    basis: dict[int, dict[int, int]] = {}
    for i in range(dim):
        row = mat.get(i, {})
        while row:
            col = min(row.keys())
            if col in basis:
                brow = basis[col]
                f = row[col]
                for c2, v2 in brow.items():
                    nv = (row.get(c2, 0) - f * v2) % p
                    if nv == 0:
                        row.pop(c2, None)
                    else:
                        row[c2] = nv
            else:
                inv = pow(row[col], p - 2, p)
                basis[col] = {c2: (v2 * inv) % p for c2, v2 in row.items()}
                break
    return len(basis)


def S_fp(A: list[list[int]], parties: list[int], p: int, q: int, n: int, certify_sign_f2: bool = False) -> Fraction:
    if p == 2 and certify_sign_f2:
        rk, sgn = replica_gauss_sum_f2(A, parties, q, n)
        check(sgn == 1, f"Non-positive F_2 Gauss sum (sgn={sgn}) for q={q}, n={n}")
    else:
        rk = fp_rank_sparse(A, parties, p, q, n)
    check(rk % 2 == 0, f"Odd replica rank {rk} for p={p}, q={q}, n={n}")
    return Fraction(rk, 2 * (n - 1) * (n ** (q - 2)))


def merged_S_fp(
    A: list[list[int]],
    orig_parties: list[int],
    blocks: list[tuple[int, ...]],
    p: int,
    n: int,
    certify_sign_f2: bool = False,
) -> Fraction:
    pmap = {orig: bi for bi, blk in enumerate(blocks) for orig in blk}
    return S_fp(A, [pmap[x] for x in orig_parties], p, len(blocks), n, certify_sign_f2=certify_sign_f2)


# Exact F_4 arithmetic: {0, 1, 2=zeta, 3=zeta^2}, add=XOR
F4_MUL = (
    (0, 0, 0, 0),
    (0, 1, 2, 3),
    (0, 2, 3, 1),
    (0, 3, 1, 2),
)
F4_INV = (0, 1, 3, 2)


def f4_rank(H: list[list[int]]) -> int:
    n = len(H)
    M = [row[:] for row in H]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = F4_INV[M[r][c]]
        M[r] = [F4_MUL[x][inv] for x in M[r]]
        for i in range(n):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] ^ F4_MUL[f][M[r][j]] for j in range(n)]
        r += 1
    return r


def fp_dense_rank(M: list[list[int]], p: int) -> int:
    n = len(M)
    A = [[x % p for x in row] for row in M]
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, n) if A[i][c] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = pow(A[r][c], p - 2, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[r][j]) % p for j in range(n)]
        r += 1
    return r


def semisimple_S_via_chars_fp(
    A: list[list[int]],
    parties: list[int],
    q: int,
    n: int,
    p_split: int,
    zeta: int,
) -> tuple[Fraction, bool]:
    N = len(A)
    pows = [pow(zeta, k, p_split) for k in range(n)]
    check(pows[0] == 1 and pow(zeta, n, p_split) == 1, "Invalid root of unity")
    for k in range(1, n):
        check(pows[k] != 1, "zeta not primitive of order n")
    tot_rk = 0
    all_even = True
    for w_prefix in product(range(n), repeat=q - 1):
        w = w_prefix + (0,)
        D = [pows[w[parties[u]]] for u in range(N)]
        C = [[(A[u][v] * (D[u] - D[v])) % p_split for v in range(N)] for u in range(N)]
        for u in range(N):
            check(C[u][u] == 0, "Nonzero commutator diagonal")
            for v in range(u + 1, N):
                check((C[u][v] + C[v][u]) % p_split == 0, "Commutator not skew-symmetric")
        rk = fp_dense_rank(C, p_split)
        if rk % 2 != 0:
            all_even = False
        tot_rk += rk
    return Fraction(tot_rk, 2 * (n - 1) * (n ** (q - 2))), all_even


def semisimple_S_via_chars_f4(
    A: list[list[int]],
    parties: list[int],
    q: int,
) -> tuple[Fraction, bool]:
    N = len(A)
    pows = (1, 2, 3)
    tot_rk = 0
    all_even = True
    for w_prefix in product(range(3), repeat=q - 1):
        w = w_prefix + (0,)
        D = [pows[w[parties[u]]] for u in range(N)]
        C = [[F4_MUL[A[u][v] & 1][D[u] ^ D[v]] for v in range(N)] for u in range(N)]
        for u in range(N):
            check(C[u][u] == 0, "Nonzero F4 commutator diagonal")
            for v in range(u + 1, N):
                check(C[u][v] == C[v][u], "F4 commutator not alternating")
        rk = f4_rank(C)
        if rk % 2 != 0:
            all_even = False
        tot_rk += rk
    return Fraction(tot_rk, 2 * 2 * (3 ** (q - 2))), all_even


def exact_det_frac(mat: list[list[Fraction]]) -> Fraction:
    n = len(mat)
    A = [[Fraction(x) for x in row] for row in mat]
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            det = -det
        det *= A[c][c]
        inv = frac_div(Fraction(1), A[c][c])
        for i in range(c + 1, n):
            f = A[i][c] * inv
            for j in range(c, n):
                A[i][j] -= f * A[c][j]
    return det


def partitions_k(items: list[int], k: int):
    if k == 1:
        yield [tuple(items)]
        return
    if len(items) == k:
        yield [(x,) for x in items]
        return
    first = items[0]
    for p in partitions_k(items[1:], k - 1):
        yield [(first,)] + p
    for p in partitions_k(items[1:], k):
        for i in range(len(p)):
            yield p[:i] + [(first,) + p[i]] + p[i + 1:]


def g_edges(N: int, edges: list[tuple[int, int]], w_override: dict[tuple[int, int], int] | None = None) -> list[list[int]]:
    A = [[0] * N for _ in range(N)]
    for u, v in edges:
        val = 1 if (w_override is None or (u, v) not in w_override) else w_override[(u, v)]
        A[u][v] = val
        A[v][u] = val
    return A


def five_party_sums_f2(A: list[list[int]], parties: list[int], n: int, certify_sign: bool = False) -> tuple[Fraction, ...]:
    S5 = S_fp(A, parties, 2, 5, n, certify_sign_f2=certify_sign)
    P2111 = sum(
        (merged_S_fp(A, parties, [pair] + [(x,) for x in range(5) if x not in pair], 2, n, certify_sign_f2=certify_sign)
         for pair in combinations(range(5), 2)),
        Fraction(0),
    )
    P311 = sum(
        (merged_S_fp(A, parties, [tri] + [(x,) for x in range(5) if x not in tri], 2, n, certify_sign_f2=certify_sign)
         for tri in combinations(range(5), 3)),
        Fraction(0),
    )
    P221 = Fraction(0)
    for s in range(5):
        rem = [x for x in range(5) if x != s]
        for j in range(1, 4):
            p1 = (rem[0], rem[j])
            p2 = tuple(x for x in rem if x not in p1)
            P221 += merged_S_fp(A, parties, [(s,), p1, p2], 2, n, certify_sign_f2=certify_sign)
    P41 = sum(
        (merged_S_fp(A, parties, [(s,), tuple(x for x in range(5) if x != s)], 2, n, certify_sign_f2=certify_sign)
         for s in range(5)),
        Fraction(0),
    )
    P32 = sum(
        (merged_S_fp(A, parties, [pair, tuple(x for x in range(5) if x not in pair)], 2, n, certify_sign_f2=certify_sign)
         for pair in combinations(range(5), 2)),
        Fraction(0),
    )
    return (S5, P2111, P311, P221, P41, P32)


def delta_gauss_5_4(vals: tuple[Fraction, ...]) -> Fraction:
    S5, P2111, P311, P221, P41, P32 = vals
    return (
        S5
        - Fraction(1, 4) * P2111
        + Fraction(1, 8) * P311
        + Fraction(1, 16) * P221
        - Fraction(3, 32) * P41
        - Fraction(1, 32) * P32
    )


def vec_q6_n_fp(A: list[list[int]], pts: list[int], p: int, n: int) -> list[Fraction]:
    s6 = S_fp(A, pts, p, 6, n)
    p21111 = sum(
        (merged_S_fp(A, pts, [pair] + [(x,) for x in range(6) if x not in pair], p, n)
         for pair in combinations(range(6), 2)),
        Fraction(0),
    )
    K6 = s6 - Fraction(1, 5) * p21111
    p3111 = sum(
        (merged_S_fp(A, pts, [tri] + [(x,) for x in range(6) if x not in tri], p, n)
         for tri in combinations(range(6), 3)),
        Fraction(0),
    )
    p2211 = Fraction(0)
    for p1 in combinations(range(6), 2):
        rem = [x for x in range(6) if x not in p1]
        for p2 in combinations(rem, 2):
            if p1 > p2:
                continue
            p2211 += merged_S_fp(A, pts, [p1, p2] + [(x,) for x in rem if x not in p2], p, n)
    p411, p321, p222 = Fraction(0), Fraction(0), Fraction(0)
    for blks in partitions_k(list(range(6)), 3):
        sh = tuple(sorted((len(b) for b in blks), reverse=True))
        val = merged_S_fp(A, pts, blks, p, n)
        if sh == (4, 1, 1):
            p411 += val
        elif sh == (3, 2, 1):
            p321 += val
        elif sh == (2, 2, 2):
            p222 += val
    p51, p42, p33 = Fraction(0), Fraction(0), Fraction(0)
    for mask in range(1, 1 << 5):
        X = tuple([0] + [j for j in range(1, 6) if not ((mask >> (j - 1)) & 1)])
        Xc = tuple([j for j in range(1, 6) if ((mask >> (j - 1)) & 1)])
        sh = tuple(sorted((len(X), len(Xc)), reverse=True))
        val = merged_S_fp(A, pts, [X, Xc], p, n)
        if sh == (5, 1):
            p51 += val
        elif sh == (4, 2):
            p42 += val
        elif sh == (3, 3):
            p33 += val
    return [K6, p3111, p2211, p411, p321, p222, p51, p42, p33]


# =============================================================================
# 6 Exact Verification Modules
# =============================================================================

def verify_module_1_coxeter_n2() -> dict:
    """Theorem 1: Exact Coxeter n=2 factorization (with sgn==1 Arf certification for p=2) + Z_4 Pauli audit."""
    tested = []
    graphs = [
        ("K3", g_edges(3, [(0, 1), (1, 2), (0, 2)]), [0, 1, 2], 3),
        ("C4_w", g_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)], {(0, 3): 2}), [0, 1, 2, 3], 4),
        ("K4", g_edges(4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]), [0, 1, 2, 3], 4),
        ("C5", g_edges(5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]), [0, 1, 2, 3, 4], 5),
        ("P6_5p", g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)]), [0, 1, 2, 3, 4, 0], 5),
        ("AME6", g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (1, 5)]), [0, 1, 2, 3, 4, 5], 6),
    ]
    f2_arf_certified = 0
    for name, A, pts, q in graphs:
        for p in (2, 3, 5):
            if q == 6 and p > 2:
                continue
            Ap = [[(1 if (p == 2 and x != 0) else x % p) for x in row] for row in A]
            sq = S_fp(Ap, pts, p, q, 2, certify_sign_f2=(p == 2))
            if p == 2:
                f2_arf_certified += 1
            cut_sum = Fraction(0)
            for mask in range(1, 1 << (q - 1)):
                X = tuple([0] + [j for j in range(1, q) if not ((mask >> (j - 1)) & 1)])
                Xc = tuple([j for j in range(1, q) if ((mask >> (j - 1)) & 1)])
                cut_sum += merged_S_fp(Ap, pts, [X, Xc], p, 2, certify_sign_f2=(p == 2))
            pred = cut_sum * Fraction(1, 1 << (q - 2))
            check(sq == pred, f"Coxeter n=2 failed on {name} p={p} q={q}: {sq} vs {pred}")
            tested.append({"graph": name, "p": p, "q": q, "S2_q": str(sq)})

    # Explicit Z_4 unnormalized-Pauli sign cancellation audit on non-CSS K_4 (which has CUBIC Hermitian phi!)
    # Represent unnormalized U(a, b) = X^a Z^b on 4 qubits; g(a, b) = i^{eta(a, b)} U(a, b).
    # K_4 generators (all eta = 0): g0=(1000,0111), g1=(0100,1011), g2=(0010,1101), g3=(0001,1110).
    # Exact Z_4 multiplication law: eta(v1 + v2) = eta(v1) + eta(v2) + 2*(b1 . a2) mod 4.
    gens = [
        ((1, 0, 0, 0), (0, 1, 1, 1)),
        ((0, 1, 0, 0), (1, 0, 1, 1)),
        ((0, 0, 1, 0), (1, 1, 0, 1)),
        ((0, 0, 0, 1), (1, 1, 1, 0)),
    ]
    stab_eta: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    for mask in range(16):
        a = [0, 0, 0, 0]
        b = [0, 0, 0, 0]
        eta = 0
        for gi in range(4):
            if (mask >> gi) & 1:
                ga, gb = gens[gi]
                ba = sum(b[qidx] * ga[qidx] for qidx in range(4)) & 1
                eta = (eta + 2 * ba) % 4
                for qidx in range(4):
                    a[qidx] ^= ga[qidx]
                    b[qidx] ^= gb[qidx]
        ab = sum(a[qidx] * b[qidx] for qidx in range(4)) & 1
        check(eta % 2 == ab, f"Stabilizer Hermiticity mismatch eta={eta}, a.b={ab}")
        stab_eta[(tuple(a), tuple(b))] = eta
    # Verify cubic Hermitian phase on g0*g1*g2: a=(1,1,1,0), b=(0,0,0,1), a.b=0, eta=2 -> phi = (eta - a.b)/2 = 1 (-XXXZ)!
    check(stab_eta[((1, 1, 1, 0), (0, 0, 0, 1))] == 2, "Expected cubic sign -XXXZ on K_4")

    # Audit ALL valid (w_T)_{T subset [3]} tuples for q=4, n=2 (8 replicas, 4 parties A={0}, B={1}, C={2}, D={3})
    # AND for a 5-qubit non-CSS graph state K_4 + Bell/edge partitioned into q=4 parties A={0,4}, B={1}, C={2}, D={3}
    # so L_X is non-trivial across multiple subsets T!
    # Build K_4 + vertex 4 connected to 0, 1 (5 qubits, q=4 parties: A={0,4}, B={1}, C={2}, D={3})!
    adj5 = g_edges(5, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (0, 4), (1, 4)])
    gens5 = []
    for u in range(5):
        ga = tuple(1 if qidx == u else 0 for qidx in range(5))
        gb = tuple(adj5[u][qidx] for qidx in range(5))
        gens5.append((ga, gb))
    stab5_eta: dict[tuple[tuple[int, ...], tuple[int, ...]], int] = {}
    for mask in range(32):
        a = [0] * 5
        b = [0] * 5
        eta = 0
        for gi in range(5):
            if (mask >> gi) & 1:
                ga, gb = gens5[gi]
                ba = sum(b[qidx] * ga[qidx] for qidx in range(5)) & 1
                eta = (eta + 2 * ba) % 4
                for qidx in range(5):
                    a[qidx] ^= ga[qidx]
                    b[qidx] ^= gb[qidx]
        stab5_eta[(tuple(a), tuple(b))] = eta
    pts5 = (0, 1, 2, 3, 0)  # q=4 parties: 0={0,4}, 1={1}, 2={2}, 3={3}
    # Find L_{X_T} for every T subset {0, 1, 2} (where X_T = {0,1,2} \ T, party 3 always zero!)
    L_XT: dict[int, list[tuple[tuple[int, ...], tuple[int, ...]]]] = {}
    for T_mask in range(8):
        allowed_parties = {k for k in range(3) if not ((T_mask >> k) & 1)}
        L_XT[T_mask] = [
            v for v in stab5_eta
            if all((v[0][qidx] == 0 and v[1][qidx] == 0) for qidx in range(5) if pts5[qidx] not in allowed_parties)
        ]
    # Enumerate EVERY valid tuple (w_T) for q=4, n=2 and verify exact Z_4 total phase Theta == 0 mod 4!
    z4_tuples_checked = 0
    for w_tuple in product(*(L_XT[T_mask] for T_mask in range(8))):
        # Reconstruct v^(r) for all 8 replicas r in {0,1}^3 via Boolean Mobius sum
        v_rep = {}
        theta = 0
        for r in range(8):
            a = [0] * 5
            b = [0] * 5
            for T_mask in range(8):
                if (T_mask & r) == T_mask:
                    wa, wb = w_tuple[T_mask]
                    for qidx in range(5):
                        a[qidx] ^= wa[qidx]
                        b[qidx] ^= wb[qidx]
            vt = (tuple(a), tuple(b))
            v_rep[r] = vt
            theta = (theta + stab5_eta[vt]) % 4
        # Add 2-cycle trace phases: for each party k in {0,1,2} and each pair (r, r^(1<<k)) with bit k == 0
        for k in range(3):
            q_in_k = [qidx for qidx in range(5) if pts5[qidx] == k]
            for r in range(8):
                if (r >> k) & 1:
                    continue
                vr = v_rep[r]
                vr2 = v_rep[r ^ (1 << k)]
                for qidx in q_in_k:
                    check(vr[0][qidx] == vr2[0][qidx] and vr[1][qidx] == vr2[1][qidx], "2-cycle mismatch")
                ab_k = sum(vr[0][qidx] * vr[1][qidx] for qidx in q_in_k) & 1
                theta = (theta + 2 * ab_k) % 4
        check(theta == 0, f"Nonzero Z_4 total phase Theta={theta}!")
        z4_tuples_checked += 1
    expected_count = 1
    for T_mask in range(8):
        expected_count *= len(L_XT[T_mask])
    check(z4_tuples_checked == expected_count and z4_tuples_checked >= 16, f"Unexpected q=4 Z_4 tuple count {z4_tuples_checked}")
    return {
        "coxeter_cases_verified": len(tested),
        "f2_n2_arf_certified_graphs": f2_arf_certified,
        "non_css_q4_z4_tuples_all_zero_mod4": z4_tuples_checked,
    }


def verify_module_2_semisimple_and_commutator() -> dict:
    """Theorem 2: Alternating commutator rank formula, evenness, and exact collapse for p nmid n."""
    A_P6 = g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)])
    A_C5 = g_edges(5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
    A_AME6 = g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (2, 3), (3, 4), (4, 5), (1, 5)])

    commutator_matches = 0
    for nm, Ag, pts, q in [
        ("C5_q5", A_C5, [0, 1, 2, 3, 4], 5),
        ("P6_q5", A_P6, [0, 1, 2, 3, 4, 0], 5),
        ("AME6_q4", A_AME6, [0, 1, 2, 3, 0, 1], 4),
    ]:
        s_char, even_ok = semisimple_S_via_chars_f4(Ag, pts, q)
        s_full = S_fp(Ag, pts, 2, q, 3, certify_sign_f2=True)
        check(even_ok, f"Odd character rank in {nm}")
        check(s_char == s_full, f"Char formula mismatch on {nm}: {s_char} vs {s_full}")
        commutator_matches += 1

    # F_5 (zeta=2, order 4) and F_7 (zeta=2, order 3) exact odd-prime commutator checks
    s_char_5, even_5 = semisimple_S_via_chars_fp(A_P6, [0, 1, 2, 3, 1, 0], 4, 4, 5, 2)
    s_full_5 = S_fp(A_P6, [0, 1, 2, 3, 1, 0], 5, 4, 4)
    check(even_5 and s_char_5 == s_full_5 == Fraction(13, 4), f"F_5 char mismatch: {s_char_5} vs {s_full_5}")
    commutator_matches += 1

    s_char_7, even_7 = semisimple_S_via_chars_fp(A_P6, [0, 1, 2, 3, 1, 0], 4, 3, 7, 2)
    s_full_7 = S_fp(A_P6, [0, 1, 2, 3, 1, 0], 7, 4, 3)
    check(even_7 and s_char_7 == s_full_7 == Fraction(10, 3), f"F_7 char mismatch: {s_char_7} vs {s_full_7}")
    commutator_matches += 1

    # Link3_C4_w2 = C_4(1,1,1,-1) at q=4, n=3 across primes p=2, 3, 5, 7
    link_results = {}
    for p in (2, 3, 5, 7):
        Ag = g_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)], {(0, 3): p - 1})
        pts = [0, 1, 2, 3]
        s4 = S_fp(Ag, pts, p, 4, 3, certify_sign_f2=(p == 2))
        t211 = sum(
            (merged_S_fp(Ag, pts, [(i, j), (k,), (l,)], p, 3, certify_sign_f2=(p == 2))
             for (i, j) in combinations(range(4), 2)
             for k, l in [tuple(x for x in range(4) if x not in (i, j))]),
            Fraction(0),
        )
        u = sum((merged_S_fp(Ag, pts, [(i,), tuple(x for x in range(4) if x != i)], p, 3) for i in range(4)), Fraction(0))
        v = sum((merged_S_fp(Ag, pts, [(0, i), tuple(x for x in range(1, 4) if x != i)], p, 3) for i in range(1, 4)), Fraction(0))
        delta = s4 - Fraction(1, 3) * t211 + Fraction(2, 9) * u + Fraction(1, 9) * v
        expected = Fraction(-2, 9) if p == 3 else Fraction(0)
        check(delta == expected, f"Link3_C4_w2 p={p}: got {delta}, expected {expected}")
        link_results[str(p)] = {"S4": str(s4), "delta": str(delta)}

    # Semisimple collapse at (p=2, q=5, n=3) on P_6
    vals_p6_n3 = five_party_sums_f2(A_P6, [0, 1, 2, 3, 4, 0], 3, certify_sign=True)
    S5, P2111, P311, P221, P41, P32 = vals_p6_n3
    res_p6_n3 = (
        S5
        - Fraction(1, 4) * P2111
        + Fraction(5, 36) * P311
        + Fraction(1, 18) * P221
        - Fraction(1, 9) * P41
        - Fraction(1, 36) * P32
    )
    check(res_p6_n3 == 0, f"P_6 failed semisimple collapse at (p=2, q=5, n=3): {res_p6_n3}")
    return {
        "commutator_matches_verified": commutator_matches,
        "link3_c4_w2_by_prime": link_results,
        "P6_p2_q5_n3_semisimple_residual": str(res_p6_n3),
    }


def verify_module_3_modular_defect_psi4_and_qutrit_imposs() -> dict:
    """Theorem 3(a) & Theorem 4(a),(b): Exact Psi_4 rank table, 13/13 mergers, ALL 3-party leaf mergers (3-block core AND 2-block core + leaf), and same-prime (3,4,3) dual vector."""
    A_P6 = g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)])
    pts4 = [0, 1, 2, 3, 1, 0]
    table = []
    for n in (2, 3, 4, 5, 6):
        semi = 3 * n ** 3 - 2 * n ** 2 - n
        modu = semi - (n - 1) * (n - 2)
        primes = (2, 3, 5) if n == 6 else (2, 3, 5, 7)
        row = {"n": n, "semi_half_rank": semi, "mod_half_rank": modu, "by_prime": {}}
        for p in primes:
            rk = fp_rank_sparse(A_P6, pts4, p, 4, n)
            check(rk % 2 == 0, f"Odd rank on Psi_4 n={n} p={p}")
            half_rk = rk // 2
            expected = modu if (n % p == 0) else semi
            check(half_rk == expected, f"Psi_4 mismatch n={n} p={p}: got {half_rk}, expected {expected}")
            row["by_prime"][str(p)] = half_rk
        table.append(row)

    # Check ALL 13/13 lower-party mergers of Psi_4^(3) against odd-prime semisimple p=7!
    mergers_13_checked = 0
    for k in (3, 2):
        for blks in partitions_k([0, 1, 2, 3], k):
            v3 = merged_S_fp(A_P6, pts4, blks, 3, 3)
            v7 = merged_S_fp(A_P6, pts4, blks, 7, 3)
            check(v3 == v7, f"Psi_4 merger {blks} differed between p=3 and p=7: {v3} vs {v7}")
            mergers_13_checked += 1
    check(mergers_13_checked == 13, f"Expected 13 mergers of Psi_4, got {mergers_13_checked}")

    # Check ALL 3-party mergers of Psi_q (with 2 leaves on vertex 2) across p in {2, 3, 5, 7}, n in {3, 4, 5}:
    # (a) 3-block core mergers (6 core pairs x 4 leaf placements x 3 values of n = 72 checks) AND
    # (b) 2-block core partitions (7 bipartitions of {0,1,2,3}) + isolated leaf in block 2 (x 2 placements x 3 values of n = 42 checks)!
    A8 = g_edges(8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6), (2, 7)])
    core_3blk_leaf_checks = 0
    for (i, j) in combinations(range(4), 2):
        rem = [x for x in range(4) if x not in (i, j)]
        blks = [(i, j), (rem[0],), (rem[1],)]
        pmap = {orig: bi for bi, blk in enumerate(blks) for orig in blk}
        b2 = pmap[2]
        others = [b for b in range(3) if b != b2]
        for l6, l7 in [(b2, b2), (others[0], b2), (others[1], b2), (others[0], others[1])]:
            pts = [pmap[0], pmap[1], pmap[2], pmap[3], pmap[1], pmap[0], l6, l7]
            for n in (3, 4, 5):
                rks = [fp_rank_sparse(A8, pts, p, 3, n) for p in (2, 3, 5, 7)]
                check(len(set(rks)) == 1, f"Core-3blk leaf 3-party jump on ({i},{j}) n={n}: {rks}")
                core_3blk_leaf_checks += 1

    core_2blk_leaf_checks = 0
    for blks in partitions_k([0, 1, 2, 3], 2):
        pmap = {orig: bi for bi, blk in enumerate(blks) for orig in blk}
        b2 = pmap[2]
        b_other = 1 - b2
        for l7 in (b2, b_other):
            pts = [pmap[0], pmap[1], pmap[2], pmap[3], pmap[1], pmap[0], 2, l7]
            for n in (3, 4, 5):
                rks = [fp_rank_sparse(A8, pts, p, 3, n) for p in (2, 3, 5, 7)]
                check(len(set(rks)) == 1, f"Core-2blk+leaf 3-party jump on {blks} n={n}: {rks}")
                core_2blk_leaf_checks += 1

    core_1blk_leaf_checks = 0
    pts_1blk = [0, 0, 0, 0, 0, 0, 1, 2]
    for n in (3, 4, 5):
        rks = [fp_rank_sparse(A8, pts_1blk, p, 3, n) for p in (2, 3, 5, 7)]
        check(len(set(rks)) == 1 and rks[0] == 2 * (n * n - 1), f"Core-1blk+2leaves jump n={n}: {rks}")
        core_1blk_leaf_checks += 1

    # Same-prime (p=3, q=4, n=3) impossibility using ONLY unit-weight qutrit graph states!
    def vec_q4_n3_p3(A: list[list[int]], pts: list[int]) -> list[Fraction]:
        s4 = S_fp(A, pts, 3, 4, 3)
        t211 = sum(
            (merged_S_fp(A, pts, [(i, j), (k,), (l,)], 3, 3)
             for (i, j) in combinations(range(4), 2)
             for k, l in [tuple(x for x in range(4) if x not in (i, j))]),
            Fraction(0),
        )
        u = sum((merged_S_fp(A, pts, [(i,), tuple(x for x in range(4) if x != i)], 3, 3) for i in range(4)), Fraction(0))
        v = sum((merged_S_fp(A, pts, [(0, i), tuple(x for x in range(1, 4) if x != i)], 3, 3) for i in range(1, 4)), Fraction(0))
        return [s4, t211, u, v]

    M4 = [
        vec_q4_n3_p3(g_edges(4, [(0, 1)]), [0, 1, 2, 3]),
        vec_q4_n3_p3(g_edges(4, [(0, 1), (0, 2), (0, 3)]), [0, 1, 2, 3]),
        vec_q4_n3_p3(g_edges(4, [(0, 1), (1, 2), (2, 3), (0, 3)]), [0, 1, 2, 3]),
        vec_q4_n3_p3(A_P6, pts4),
    ]
    det4 = exact_det_frac(M4)
    check(det4 == Fraction(8, 27), f"Expected det4=8/27, got {det4}")
    w4 = (0, -1, 7, -4)
    dots4 = [sum((w4[r] * M4[r][c] for r in range(4)), Fraction(0)) for c in range(4)]
    check(dots4 == [Fraction(4, 9), Fraction(0), Fraction(0), Fraction(0)], f"Bad qutrit (3,4,3) dual dots: {dots4}")
    return {
        "psi4_rank_table": table,
        "psi4_mergers_checked_vs_p7": mergers_13_checked,
        "core_3blk_leaf_checks_zero_jump": core_3blk_leaf_checks,
        "core_2blk_leaf_checks_zero_jump": core_2blk_leaf_checks,
        "core_1blk_leaf_checks_zero_jump": core_1blk_leaf_checks,
        "same_prime_p3_q4_n3_det": str(det4),
        "same_prime_p3_q4_n3_dual_w": list(w4),
        "same_prime_p3_q4_n3_dual_dots": [str(x) for x in dots4],
    }


def verify_module_4_exhaustive_5qubit_and_minimal_6qubit() -> dict:
    """Theorem 3(b): All 34 5-qubit classes (sgn==1 certified!) + all 51/51 C_5 & P_6 partitions + det=25/512."""
    seen: set[tuple[int, ...]] = set()
    classes_5: list[list[list[int]]] = []
    labeled_count = 0
    for mask in range(1 << 10):
        idx = 0
        A = [[0] * 5 for _ in range(5)]
        for i in range(5):
            for j in range(i + 1, 5):
                if (mask >> idx) & 1:
                    A[i][j] = A[j][i] = 1
                idx += 1
        canon = min(
            tuple(A[perm[i]][perm[j]] for i in range(5) for j in range(i + 1, 5))
            for perm in permutations(range(5))
        )
        if canon not in seen:
            seen.add(canon)
            classes_5.append(A)
        labeled_count += 1
    check(len(classes_5) == 34 and labeled_count == 1024, "5-qubit graph enumeration mismatch")

    classes_5_verified = 0
    total_5qubit_partitions_sgn_certified = 0
    for A in classes_5:
        # Certify sgn == 1 on ALL 51/51 partitions (5-, 4-, 3-, and 2-party!) of EVERY isomorphism class!
        vals = five_party_sums_f2(A, [0, 1, 2, 3, 4], 4, certify_sign=True)
        check(delta_gauss_5_4(vals) == 0, f"Unexpected 5-qubit violation: {delta_gauss_5_4(vals)}")
        classes_5_verified += 1
        total_5qubit_partitions_sgn_certified += 51
    check(total_5qubit_partitions_sgn_certified == 1734, "Expected 34*51=1734 sign-certified partitions")

    # Also certify sgn == 1 across ALL 51/51 partitions of non-bipartite C_5 at n=4!
    A_C5 = g_edges(5, [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)])
    c5_partitions_sgn_ok = 0
    for k in (5, 4, 3, 2):
        for blks in partitions_k([0, 1, 2, 3, 4], k):
            pmap = {orig: bi for bi, blk in enumerate(blks) for orig in blk}
            _, sgn = replica_gauss_sum_f2(A_C5, [pmap[x] for x in range(5)], k, 4)
            check(sgn == 1, f"Non-positive Gauss sum on C_5 partition {blks}")
            c5_partitions_sgn_ok += 1
    check(c5_partitions_sgn_ok == 51, f"Expected 51 C_5 partitions, got {c5_partitions_sgn_ok}")

    # Six named qubit graph states -> exact 6x6 matrix, det = 25/512, dual w = (0, -10, 3, -5, 2, 5)
    A_P6 = g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5)])
    named6 = [
        ("Bell5", g_edges(5, [(0, 1)]), [0, 1, 2, 3, 4]),
        ("GHZ3", g_edges(5, [(0, 1), (0, 2)]), [0, 1, 2, 3, 4]),
        ("GHZ5", g_edges(5, [(0, 1), (0, 2), (0, 3), (0, 4)]), [0, 1, 2, 3, 4]),
        ("P5", g_edges(5, [(0, 1), (1, 2), (2, 3), (3, 4)]), [0, 1, 2, 3, 4]),
        ("C5", A_C5, [0, 1, 2, 3, 4]),
        ("P6", A_P6, [0, 1, 2, 3, 4, 0]),
    ]
    mat6: list[list[Fraction]] = []
    named_summary = {}
    for nm, Ag, pts in named6:
        rk, sgn = replica_gauss_sum_f2(Ag, pts, 5, 4)
        check(sgn == 1, f"Non-positive Gauss sum on {nm}: sgn={sgn}")
        vals = five_party_sums_f2(Ag, pts, 4, certify_sign=(nm == "P6"))
        d = delta_gauss_5_4(vals)
        if nm == "P6":
            check(rk == 1212 and d == Fraction(1, 32), f"P6 mismatch: rk={rk}, delta={d}")
        else:
            check(d == 0, f"{nm} unexpected delta={d}")
        mat6.append(list(vals))
        named_summary[nm] = {
            "rk_S5": rk,
            "gauss_sign": sgn,
            "tuple": [str(x) for x in vals],
            "delta_gauss": str(d),
        }

    det6 = exact_det_frac(mat6)
    check(det6 == Fraction(25, 512), f"Expected det6=25/512, got {det6}")
    w6 = (0, -10, 3, -5, 2, 5)
    dots6 = [sum((w6[r] * mat6[r][c] for r in range(6)), Fraction(0)) for c in range(6)]
    check(dots6 == [Fraction(5, 32), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)], f"Bad w6 dots: {dots6}")

    # Exhaustive comparison of ALL 51/51 partitions of P_6 at n=4 (p=2 vs semisimple F_5 chars)
    p6_partitions_compared = 0
    p6_diffs = []
    for k in (5, 4, 3, 2):
        for blks in partitions_k([0, 1, 2, 3, 4], k):
            pmap = {orig: bi for bi, blk in enumerate(blks) for orig in blk}
            npts = [pmap[x] for x in [0, 1, 2, 3, 4, 0]]
            v2 = S_fp(A_P6, npts, 2, k, 4, certify_sign_f2=True)
            vs, ev = semisimple_S_via_chars_fp(A_P6, npts, k, 4, 5, 2)
            check(ev, "Odd char rank in P6 partition")
            if v2 != vs:
                p6_diffs.append((k, blks, str(v2 - vs)))
            p6_partitions_compared += 1
    check(p6_partitions_compared == 51, f"Expected 51 P6 partitions, got {p6_partitions_compared}")
    expected_be_blks = [(0,), (1, 4), (2,), (3,)]
    check(
        len(p6_diffs) == 1
        and p6_diffs[0][0] == 4
        and sorted(tuple(sorted(b)) for b in p6_diffs[0][1]) == expected_be_blks
        and p6_diffs[0][2] == "-1/8",
        f"Unexpected P6 diffs: {p6_diffs}",
    )

    return {
        "five_qubit_isomorphism_classes_verified_all_51_partitions_sgn1": classes_5_verified,
        "five_qubit_total_partitions_sgn1_certified": total_5qubit_partitions_sgn_certified,
        "five_qubit_labeled_graphs_covered_by_S5_symmetry": labeled_count,
        "c5_all_partitions_sgn1": c5_partitions_sgn_ok,
        "six_state_matrix": named_summary,
        "six_state_exact_det": str(det6),
        "six_state_dual_dots": [str(x) for x in dots6],
        "P6_all_partitions_compared_vs_F5": p6_partitions_compared,
        "P6_only_modular_diff_partition": [list(b) for b in expected_be_blks],
        "P6_only_modular_diff": p6_diffs[0][2],
    }


def verify_module_5_same_prime_q6_impossibility_and_all_202_phi6() -> dict:
    """Theorem 4(c): ALL 202/202 partitions of Phi_6 at (2,6,4) + exact Delta_Gauss^(6,4) + same-prime dual-vector impossibility at (2,6,4) and (3,6,3)."""
    A_Phi6 = g_edges(7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6)])
    pts_Phi6 = [0, 1, 2, 3, 4, 0, 5]

    # 1. Exhaustively compare ALL 202/202 partitions (k = 6, 5, 4, 3, 2) of Phi_6 at (p=2, q=6, n=4) vs F_5 chars!
    phi6_compared_202 = 0
    phi6_diffs: list[tuple[int, list[tuple[int, ...]], Fraction]] = []
    for k in (6, 5, 4, 3, 2):
        for blks in partitions_k([0, 1, 2, 3, 4, 5], k):
            pmap = {orig: bi for bi, blk in enumerate(blks) for orig in blk}
            npts = [pmap[x] for x in pts_Phi6]
            v2 = S_fp(A_Phi6, npts, 2, k, 4)
            vs, ev = semisimple_S_via_chars_fp(A_Phi6, npts, k, 4, 5, 2)
            check(ev, "Odd char rank in Phi6")
            if v2 != vs:
                phi6_diffs.append((k, sorted(tuple(sorted(b)) for b in blks), v2 - vs))
            phi6_compared_202 += 1
    check(phi6_compared_202 == 202, f"Expected 202 Phi6 partitions, got {phi6_compared_202}")
    exp_d5_blks = [(0,), (1, 4), (2,), (3,), (5,)]
    exp_d4_blks = [(0,), (1, 4), (2, 5), (3,)]
    check(
        len(phi6_diffs) == 2
        and phi6_diffs[0] == (5, exp_d5_blks, Fraction(-1, 32))
        and phi6_diffs[1] == (4, exp_d4_blks, Fraction(-1, 8)),
        f"Unexpected Phi6 (2,6,4) diffs: {phi6_diffs}",
    )
    # Compute Delta_Gauss^(6,4)(Phi_6) directly from extracted diffs AND from the full 10-term formula!
    anom_264_from_diffs = Fraction(-1, 5) * phi6_diffs[0][2] - Fraction(-3, 80) * phi6_diffs[1][2]
    check(anom_264_from_diffs == Fraction(1, 640), f"Bad Phi6 (2,6,4) anomaly from diffs: {anom_264_from_diffs}")

    # 2. Same-prime (p=2, q=6, n=4) impossibility via 6 qubit graph states (weights: 20, -10, -28, 10, -5, 10)!
    q6_p2_states = [
        ("GHZ4_6", g_edges(6, [(0, 1), (0, 2), (0, 3)]), [0, 1, 2, 3, 4, 5]),
        ("C4_6", g_edges(6, [(0, 1), (1, 2), (2, 3), (0, 3)]), [0, 1, 2, 3, 4, 5]),
        ("GHZ5_6", g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4)]), [0, 1, 2, 3, 4, 5]),
        ("GHZ6", g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]), [0, 1, 2, 3, 4, 5]),
        ("C6", g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]), [0, 1, 2, 3, 4, 5]),
        ("Phi6", A_Phi6, pts_Phi6),
    ]
    w_264 = (20, -10, -28, 10, -5, 10)
    M_264 = [vec_q6_n_fp(Ag, pts, 2, 4) for _, Ag, pts in q6_p2_states]
    dots_264 = [sum((w_264[r] * M_264[r][c] for r in range(6)), Fraction(0)) for c in range(9)]
    check(dots_264[0] == Fraction(11, 64) and all(x == 0 for x in dots_264[1:]), f"Bad (2,6,4) dual dots: {dots_264}")

    c_64 = (
        Fraction(-7, 80), Fraction(-3, 80),
        Fraction(9, 160), Fraction(1, 64), Fraction(1, 160),
        Fraction(-3, 64), Fraction(-3, 320), Fraction(-1, 160),
    )
    deltas_64 = [
        M_264[r][0] - sum((c_64[j] * M_264[r][j + 1] for j in range(8)), Fraction(0))
        for r in range(6)
    ]
    # Also check Bell_6 explicitly on the full 10-term Delta_Gauss^(6,4) formula (= 0)
    vec_bell6 = vec_q6_n_fp(g_edges(6, [(0, 1)]), [0, 1, 2, 3, 4, 5], 2, 4)
    delta_bell6 = vec_bell6[0] - sum((c_64[j] * vec_bell6[j + 1] for j in range(8)), Fraction(0))
    check(delta_bell6 == 0, f"Unexpected Delta_Gauss^(6,4)(Bell_6): {delta_bell6}")
    check(
        deltas_64 == [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(-1, 32), Fraction(1, 640)],
        f"Unexpected full Delta_Gauss^(6,4) values: {deltas_64}",
    )

    # 3. Same-prime (p=3, q=6, n=3) impossibility via 8 qutrit graph states!
    A_Link3_6 = g_edges(6, [(0, 1), (1, 2), (2, 3), (0, 3)], {(0, 3): 2})
    A_Psi6 = g_edges(8, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (2, 6), (2, 7)])
    q6_p3_states = [
        ("GHZ3_6", g_edges(6, [(0, 1), (0, 2)]), [0, 1, 2, 3, 4, 5]),
        ("GHZ4_6", g_edges(6, [(0, 1), (0, 2), (0, 3)]), [0, 1, 2, 3, 4, 5]),
        ("GHZ5_6", g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4)]), [0, 1, 2, 3, 4, 5]),
        ("GHZ6", g_edges(6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]), [0, 1, 2, 3, 4, 5]),
        ("C6", g_edges(6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]), [0, 1, 2, 3, 4, 5]),
        ("Link3_6", A_Link3_6, [0, 1, 2, 3, 4, 5]),
        ("Phi6", A_Phi6, pts_Phi6),
        ("Psi6", A_Psi6, [0, 1, 2, 3, 1, 0, 4, 5]),
    ]
    w_363 = (-724, -1626, 2124, -636, -60, 51, 756, -408)
    M_363 = [vec_q6_n_fp(Ag, pts, 3, 3) for _, Ag, pts in q6_p3_states]
    dots_363 = [sum((w_363[r] * M_363[r][c] for r in range(8)), Fraction(0)) for c in range(9)]
    check(dots_363[0] == Fraction(376, 135) and all(x == 0 for x in dots_363[1:]), f"Bad (3,6,3) dual dots: {dots_363}")

    return {
        "phi6_p2_q6_n4_all_partitions_compared": phi6_compared_202,
        "phi6_p2_q6_n4_modular_diffs": [(k, [list(b) for b in blks], str(d)) for k, blks, d in phi6_diffs],
        "phi6_p2_q6_n4_gaussian_anomaly": str(anom_264_from_diffs),
        "delta_gauss_64_on_six_states": [str(x) for x in deltas_64],
        "same_prime_p2_q6_n4_dual_w": list(w_264),
        "same_prime_p2_q6_n4_K6_dot": str(dots_264[0]),
        "same_prime_p3_q6_n3_dual_w": list(w_363),
        "same_prime_p3_q6_n3_K6_dot": str(dots_363[0]),
    }


def verify_module_6_regression_and_bruteforce_arf() -> dict:
    """Soundness regression tests + 20 deterministic brute-force cross-checks (dim <= 8, nonzero linear terms) of symplectic_gauss_sum_f2."""
    # 4 deterministic edge cases
    check(symplectic_gauss_sum_f2([2, 1], 0, 2) == (2, 1), "Hyperbolic regression failed")
    check(symplectic_gauss_sum_f2([2, 1], 3, 2) == (2, -1), "Arf-1 regression failed")
    check(symplectic_gauss_sum_f2([2, 1, 0], 4, 3) == (2, 0), "Vanishing kernel regression failed")
    check(exact_det_frac([[Fraction(1), Fraction(2)], [Fraction(2), Fraction(4)]]) == 0, "Singular det regression failed")

    # 20 deterministic LCG-generated quadratic forms over F_2^dim (dim in {4, 6, 8}) checked against exact 2^dim brute-force sum!
    state = 20261217

    def next_bit() -> int:
        nonlocal state
        state = (1103515245 * state + 12345) & 0x7FFFFFFF
        return (state >> 16) & 1

    bruteforce_checked = 0
    seen_signs = set()
    for trial in range(20):
        dim = 4 if trial < 6 else (6 if trial < 14 else 8)
        rows = [0] * dim
        edges = []
        for i in range(dim):
            for j in range(i + 1, dim):
                if next_bit():
                    rows[i] ^= (1 << j)
                    rows[j] ^= (1 << i)
                    edges.append((i, j))
        c_bits = 0
        for i in range(dim):
            if next_bit():
                c_bits |= (1 << i)
        rk, sgn = symplectic_gauss_sum_f2(rows, c_bits, dim)
        seen_signs.add(sgn)
        # Direct exact 2^dim integer sum
        direct_sum = 0
        for x in range(1 << dim):
            val = (c_bits & x).bit_count() & 1
            for i, j in edges:
                if ((x >> i) & 1) and ((x >> j) & 1):
                    val ^= 1
            direct_sum += -1 if val else 1
        expected_sum = 0 if sgn == 0 else sgn * (1 << (dim - (rk // 2)))
        check(direct_sum == expected_sum, f"Brute-force Arf mismatch trial={trial}: direct={direct_sum}, fast={expected_sum}")
        bruteforce_checked += 1
    check(seen_signs == {-1, 0, 1}, f"Expected all three signs {{-1, 0, 1}} in brute-force tests, got {seen_signs}")
    return {
        "edge_regressions_passed": 4,
        "bruteforce_arf_cross_checks_passed": bruteforce_checked,
        "signs_exercised": sorted(seen_signs),
    }


def main() -> int:
    src = Path(__file__).resolve()
    ast_sig = audit_zero_float_ast(src)
    check(ast_sig == (0, 0, 0, 0, 0), f"Zero-float/zero-Div AST audit failed: {ast_sig}")

    cert = {
        "script": src.name,
        "ast_zero_float_and_div_signature": list(ast_sig),
        "module_1_coxeter_n2": verify_module_1_coxeter_n2(),
        "module_2_semisimple_commutator": verify_module_2_semisimple_and_commutator(),
        "module_3_modular_defect_psi4_and_qutrit_imposs": verify_module_3_modular_defect_psi4_and_qutrit_imposs(),
        "module_4_exhaustive_5qubit_and_minimal_6qubit": verify_module_4_exhaustive_5qubit_and_minimal_6qubit(),
        "module_5_same_prime_q6_impossibility_and_all_202_phi6": verify_module_5_same_prime_q6_impossibility_and_all_202_phi6(),
        "module_6_regression_and_bruteforce_arf": verify_module_6_regression_and_bruteforce_arf(),
    }

    out_dir = src.parent.parent.joinpath("certs")
    out_dir.mkdir(parents=True, exist_ok=True)
    out_path = out_dir.joinpath("zero_float_certificate.json")
    out_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"AST={ast_sig} | ALL 6 EXACT VERIFICATION MODULES PASSED -> {out_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
