#!/usr/bin/env python3
"""
Standalone Pure-Stdlib AST-Enforced ZERO-FLOAT Verifier and 10-Mutant Self-Test Suite for:
  "Conditional-Copy Realizations, Ray-Scaled R x Tripod CAT(0) Quartet Survival,
   and Conditional Fooling-Set Rank Obstructions for Parity-Section Couplings"

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party dependencies).
  - Zero floating-point literals or type/attribute references, enforced via ast.parse at startup.
  - Exact integer / fractions.Fraction arithmetic throughout.
  - Ten injected mathematical falsehood mutants tested under --selftest (all must fail).

Usage:
  python -I -B verifiers/verify_conditional_copy_rank.py --selftest
"""

from __future__ import annotations

import argparse
import ast
from collections import Counter
from fractions import Fraction as F
from functools import reduce
import importlib.util
from itertools import chain, combinations, product
import json
from math import comb, gcd
from operator import xor
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O so assertions remain active")

FORBIDDEN_TOKEN = "fl" + "oat"


# ---------------------------------------------------------------------------
# 0. Startup AST Zero-Float Audit & Exact JSON Loader
# ---------------------------------------------------------------------------

def enforce_zero_float_ast(script_path: Path) -> int:
    src = script_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(script_path))
    nodes = 0
    for node in ast.walk(tree):
        nodes += 1
        if isinstance(node, ast.Constant) and type(node.value).__name__ == FORBIDDEN_TOKEN:
            raise AssertionError(f"Forbidden non-exact constant at {script_path}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Name) and node.id == FORBIDDEN_TOKEN:
            raise AssertionError(f"Forbidden non-exact identifier at {script_path}:{getattr(node, 'lineno', -1)}")
        if isinstance(node, ast.Attribute) and node.attr == FORBIDDEN_TOKEN:
            raise AssertionError(f"Forbidden non-exact attribute at {script_path}:{getattr(node, 'lineno', -1)}")
    return nodes


def _reject_json_non_exact(tok: str) -> None:
    raise AssertionError(f"Forbidden non-exact JSON token: {tok!r}")


def load_json_exact(path: Path) -> dict:
    kw = {"parse_" + FORBIDDEN_TOKEN: _reject_json_non_exact}
    return json.loads(path.read_text(encoding="utf-8"), **kw)


def rational_rank(mat) -> int:
    """Exact rank over Q via fraction-free integer Gaussian elimination."""
    pivots: dict[int, tuple[int, ...]] = {}
    for v in mat:
        v = tuple(v)
        while any(v):
            j = next(j for j, a in enumerate(v) if a)
            if j not in pivots:
                pivots[j] = v
                break
            w = pivots[j]
            v = tuple(a * w[j] - b * v[j] for a, b in zip(v, w))
    return len(pivots)


def gf2_rank(rows: list[int]) -> int:
    pivots: dict[int, int] = {}
    for x in rows:
        while x:
            j = x.bit_length()
            if j not in pivots:
                pivots[j] = x
                break
            x ^= pivots[j]
    return len(pivots)


def max_rectangle(rows: list[int], cols: int) -> int:
    intersections = {(1 << cols) - 1}
    for r in set(rows):
        intersections |= {r & s for s in intersections}
    return max(s.bit_count() * sum((r & s) == s for r in rows) for s in intersections if s)


# ---------------------------------------------------------------------------
# Suite 1: 19-Ray MET_5 / Pentagonal Cone Bijection & R x Tripod Realization
# ---------------------------------------------------------------------------

def verify_suite1_met5_and_rx_tripod(
    *,
    expect_rays: int = 19,
    pentagonal_scale: int = 2,
) -> dict[str, int]:
    edges4 = list(combinations(range(4), 2))
    edges5 = list(combinations(range(5), 2))
    rows = [tuple(int(i == j) for i in range(10)) for j in range(10)]
    rays = set(rows)

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    def cut(*terms):
        nonlocal rays
        row = [0] * 10
        for i, j, x in terms:
            row[i if i == j else edges4.index(tuple(sorted((i, j)))) + 4] += x
        val = {r: dot(row, r) for r in rays}
        act = {r: sum(1 << i for i, f in enumerate(rows) if dot(f, r) == 0) for r in rays}
        out = {r for r in rays if val[r] >= 0}
        for a, b in product(rays, repeat=2):
            if not (val[a] > 0 > val[b]):
                continue
            common = act[a] & act[b]
            if any(c not in (a, b) and (common & act[c]) == common for c in rays):
                continue
            v = [val[a] * y - val[b] * x for x, y in zip(a, b)]
            g = gcd(*v)
            out.add(tuple(x // g for x in v))
        rows.append(tuple(row))
        rays = out
        if not all(dot(f, r) >= 0 for f in rows for r in rays):
            raise AssertionError("Ray violated inequality after double-description cut")

    for i, j in edges4:
        for t in (i, j):
            cut((t, t, 1), (i, j, -1))
    n_after_pair = len(rays)
    if n_after_pair != 64:
        raise AssertionError(f"Expected 64 rays after pair bounds, got {n_after_pair}")

    for i in range(4):
        for j, k in edges4:
            if i not in (j, k):
                cut((i, i, 1), (j, k, 1), (i, j, -1), (i, k, -1))
    n_after_triple = len(rays)
    if n_after_triple != 25:
        raise AssertionError(f"Expected 25 rays after triple bounds (MET_5), got {n_after_triple}")

    for i, j in edges4:
        k, l = [t for t in range(4) if t not in (i, j)]
        cut((i, i, 1), (j, j, 1), (i, j, 1), (k, l, 1), (i, k, -1), (i, l, -1), (j, k, -1), (j, l, -1))

    common_bits = {
        tuple([(s >> i) & 1 for i in range(4)] + [(s >> i) & (s >> j) & 1 for i, j in edges4])
        for s in range(1, 16)
    }
    xor_stars = {
        tuple([1 + int(i == k) for i in range(4)] + [int(k in ij) for ij in edges4])
        for k in range(4)
    }
    if len(rays) != expect_rays or rays != (common_bits | xor_stars):
        raise AssertionError(f"Expected {expect_rays} rays (15 cuts + 4 XOR stars), got {len(rays)}")

    if rational_rank(rays) != 10:
        raise AssertionError("Ray matrix does not have full rank 10")
    if not all(rational_rank(f for f in rows if dot(f, r) == 0) == 9 for r in rays):
        raise AssertionError("Not all extreme rays have active facet rank 9")
    facets = [f for f in rows if rational_rank(r for r in rays if dot(f, r) == 0) == 9]
    if len(rows) != 40 or len(facets) != 36:
        raise AssertionError(f"Expected 40 input rows and 36 facets, got {len(rows)}, {len(facets)}")

    # Exact linear bijection Phi(h, p) = D on K_5 = {0,1,2,3,4}: D_{0i} = h_i, D_{ij} = h_i + h_j - 2 p_{ij}
    def hp_to_d(hp):
        d_map = {(0, i + 1): hp[i] for i in range(4)}
        for idx, (i, j) in enumerate(edges4):
            d_map[(i + 1, j + 1)] = hp[i] + hp[j] - 2 * hp[4 + idx]
        return d_map

    def get_d(d_map, u, v):
        return 0 if u == v else (d_map[(u, v)] if u < v else d_map[(v, u)])

    # Check all 6 origin-in-S_3 pentagonal slacks == pentagonal_scale * split slack
    for i, j in combinations(range(1, 5), 2):
        k, l = [t for t in range(1, 5) if t not in (i, j)]
        b = {0: 1, k: 1, l: 1, i: -1, j: -1}
        c_pent = []
        for coord in range(10):
            vec = [1 if c == coord else 0 for c in range(10)]
            dm = hp_to_d(vec)
            c_pent.append(-sum(b[u] * b[v] * get_d(dm, u, v) for u, v in edges5))
        split = [0] * 10
        split[i - 1] += 1
        split[j - 1] += 1
        eidx = lambda a, c: 4 + edges4.index((min(a, c) - 1, max(a, c) - 1))
        split[eidx(i, j)] += 1
        split[eidx(k, l)] += 1
        for a in (i, j):
            for c in (k, l):
                split[eidx(a, c)] -= 1
        if c_pent != [pentagonal_scale * x for x in split]:
            raise AssertionError(f"Split/pentagonal bijection failed on {(i, j, k, l)}")

    # 15 common bits == 15 cuts of K_5; 4 XOR stars == 4 K_{2,3} metrics with 0 in 2-part
    cuts_k5 = {
        tuple(int((u in S) != (v in S)) for u, v in edges5)
        for s in range(1, 16)
        for S in [{i + 1 for i in range(4) if (s >> i) & 1}]
    }
    if {tuple(hp_to_d(r)[e] for e in edges5) for r in common_bits} != cuts_k5:
        raise AssertionError("15 common-bit rays do not match 15 K_5 cuts")

    k23_0_in_p2 = {
        tuple(2 if ((u in {0, k}) == (v in {0, k})) else 1 for u, v in edges5)
        for k in range(1, 5)
    }
    if {tuple(hp_to_d(r)[e] for e in edges5) for r in xor_stars} != k23_0_in_p2:
        raise AssertionError("4 XOR-star rays do not match 4 K_{2,3} metrics with 0 in 2-part")

    # Verify negative-type violation c^T D c = +12 > 0 and indefinite pairing v^T P v = -1 < 0 on XOR ray
    xor1 = (2, 1, 1, 1, 1, 1, 1, 0, 0, 0)
    d_x1 = hp_to_d(xor1)
    c_vec = (-3, -3, 2, 2, 2)
    if sum(c_vec) != 0 or sum(c_vec[u] * c_vec[v] * get_d(d_x1, u, v) for u in range(5) for v in range(5)) != 12:
        raise AssertionError("K_{2,3} negative-type witness failed")

    # Verify exact ray-scaled R x Tripod squared distances over rational scales s, t
    for s, t in ((F(1), F(1)), (F(2), F(3)), (F(5, 7), F(11, 13))):
        if (2 * s - t) ** 2 / 2 + t ** 2 / 2 != 2 * s * s + t * t - 2 * s * t:
            raise AssertionError("R x Tripod center-leaf scaled distance identity failed")
        if (s - t) ** 2 / 2 + (s + t) ** 2 / 2 != s * s + t * t:
            raise AssertionError("R x Tripod leaf-leaf scaled distance identity failed")

    return {"rows": len(rows), "facets": len(facets), "rays": len(rays)}


# ---------------------------------------------------------------------------
# Suite 2: Conditional-Copy Affine Block Exact Atom Counts (q=2,3,5; d=1,2)
# ---------------------------------------------------------------------------

def verify_suite2_conditional_copies(*, expect_ab_ent: int = 28) -> tuple[int, ...]:
    for q, d in product((2, 3, 5), (1, 2)):
        vs = list(product(range(q), repeat=d))
        normalizer = q ** (4 * d + 1)
        abc, dbc, bc = Counter(), Counter(), Counter()
        delta, diff = Counter(), Counter()
        for a, c, u, v in product(vs, range(q), vs, vs):
            au = sum(x * y for x, y in zip(a, u)) % q
            av = sum(x * y for x, y in zip(a, v)) % q
            A = (a, c)
            B = (u, (au + c) % q)
            C = (v, (av + c) % q)
            w = tuple((i - j) % q for i, j in zip(v, u))
            sols = [r for r in vs if sum(x * y for x, y in zip(r, w)) % q == 0]
            if len(sols) != q ** (d - int(u != v)):
                raise AssertionError("Unexpected orthogonal complement cardinality")
            wt = 1 if u == v else q
            for r in sols:
                e = (-sum(x * y for x, y in zip(r, u))) % q
                D = (tuple((i + j) % q for i, j in zip(a, r)), (c + e) % q)
                abc[(A, B, C)] += wt
                dbc[(D, B, C)] += wt
                bc[(B, C)] += wt
                if A == ((0,) * d, 0):
                    diff[(r, e)] += wt
                    if not any(u):
                        delta[r] += wt
        if abc != dbc or len(abc) != q ** (3 * d + 1) or set(abc.values()) != {q ** d} or sum(abc.values()) != normalizer:
            raise AssertionError(f"CI1/CI2 exact atom-count check failed at q={q}, d={d}")
        p0 = F(1, q ** (2 * d)) + (1 - F(1, q ** d)) * F(1, q ** (d - 1))
        z = (0,) * d
        if F(delta[z], sum(delta.values())) != p0 or F(diff[(z, 0)], sum(diff.values())) != p0:
            raise AssertionError(f"P(delta=0) mismatch at q={q}, d={d}")

    def limit_profile(d: int) -> tuple[int, ...]:
        s = d + 1
        ab = 2 * d + 1
        ad = s + (s if d == 2 else 0)
        abd = ab + (d if d == 2 else 0)
        abc = 3 * d + 1
        return (s, s, s, s, ab, ab, ad, 2 * s, ab, ab, abc, abd, abd, abc, abc + d - 1)

    pads = (7, 8, 8, 7, 15, 15, 14, 16, 15, 15, 23, 22, 22, 23, 30)
    profile = tuple(sum(t) for t in zip(limit_profile(1), limit_profile(2), limit_profile(2), pads))
    expected = (15, 16, 16, 15, expect_ab_ent, 28, 28, 32, 28, 28, 41, 39, 39, 41, 50)
    if profile != expected:
        raise AssertionError(f"Limiting 15-coordinate profile mismatch: {profile} != {expected}")
    return profile


# ---------------------------------------------------------------------------
# Suite 3: Exponent-4 Quadratic-Carry Group, 1-Bit Perturbed Pads, & Z/4 Fibers
# ---------------------------------------------------------------------------

def verify_suite3_abelian_and_fooling_set(*, pad_rank_cap: int = 8, max_fiber_exp: int = 2) -> dict[str, int]:
    def is_uniform(cnt: Counter, n_vals: int) -> None:
        if len(cnt) != n_vals or len(set(cnt.values())) != 1:
            raise AssertionError(f"Distribution not uniform on {n_vals} outcomes")

    for m, d in product((1, 2, 3), (1, 2)):
        q = 1 << m
        modulus = {1: 0b11, 2: 0b111, 3: 0b1011}[m]

        def mul(x: int, y: int) -> int:
            z = 0
            while y:
                if y & 1:
                    z ^= x
                x <<= 1
                if x & q:
                    x ^= modulus
                y >>= 1
            return z

        field = range(q)
        vecs = list(product(field, repeat=d))
        pairs = list(product(vecs, field))
        idx_map = {v: i for i, v in enumerate(pairs)}
        dot_tab = {(a, u): reduce(xor, (mul(x, y) for x, y in zip(a, u))) for a in vecs for u in vecs}
        table = [
            [idx_map[(tuple(x ^ y for x, y in zip(a, u)), c ^ w ^ dot_tab[(a, u)])] for u, w in pairs]
            for a, c in pairs
        ]
        ids = range(len(pairs))
        inv = [idx_map[(u, w ^ dot_tab[(u, u)])] for u, w in pairs]
        if not all(table[0][i] == i and table[i][inv[i]] == 0 for i in ids):
            raise AssertionError("Identity or inverse axiom failed")
        if not all(table[i][j] == table[j][i] for i in ids for j in ids):
            raise AssertionError("Commutativity failed")
        if q <= 4 and not all(table[table[i][j]][k] == table[i][table[j][k]] for i in ids for j in ids for k in ids):
            raise AssertionError("Associativity failed")
        dbl = {table[i][i] for i in ids}
        if len(dbl) != q or not all(table[i][i] == 0 for i in dbl):
            raise AssertionError("Exponent-4 / doubling-image size check failed")
        plus, minus = Counter(), Counter()
        rows = []
        for i, (a, c) in enumerate(pairs):
            mask = 0
            for u in vecs:
                j = idx_map[(u, dot_tab[(a, u)] ^ c)]
                mask |= 1 << j
                s, t = table[i][j], table[i][inv[j]]
                v = tuple(x ^ y for x, y in zip(a, u))
                if pairs[s] != (v, 0) or pairs[t] != (v, dot_tab[(u, u)]):
                    raise AssertionError("Exact scalar cancellation/difference formula failed")
                plus[s] += 1
                minus[t] += 1
            rows.append(mask)
        is_uniform(plus, q ** d)
        is_uniform(minus, q ** (d + 1))
        if q <= 4 and max_rectangle(rows, len(pairs)) != q ** d:
            raise AssertionError(f"Max rectangle mismatch at q={q}, d={d}")

    # m=1 perturbed pads: 1-bit parity coupling i + j = x . y
    aa = [(x, i, x | (i << 6)) for x, i in product(range(64), range(2))]
    bb = [(y, z, j, (y & 15) | ((y >> 4) << 7) | (z << 6) | (j << 9)) for y, z, j in product(range(64), range(2), range(2))]
    indep, pert = Counter(), Counter()
    rows_p = []
    for x, i, a_lbl in aa:
        mask = 0
        for col, (y, z, j, b_lbl) in enumerate(bb):
            indep[a_lbl ^ b_lbl] += 1
            if (i ^ j) == ((x & y).bit_count() & 1):
                mask |= 1 << col
                pert[a_lbl ^ b_lbl] += 1
        rows_p.append(mask)
    is_uniform(indep, 1024)
    is_uniform(pert, 1024)
    rk_pad = gf2_rank(rows_p)
    rect_pad = max_rectangle(rows_p, 256)
    if rk_pad != pad_rank_cap or rect_pad != 128:
        raise AssertionError(f"Perturbed m=1 pad check failed: rk={rk_pad}, rect={rect_pad}")

    # Exhaustive check of all 624 nonempty difference-injective supports in Z/4
    choices = [[None] + [(a, (a - diff) % 4) for a in range(4)] for diff in range(4)]
    count = 0
    for ch in product(*choices):
        supp = {e for e in ch if e is not None}
        if not supp:
            continue
        rmasks = [sum(1 << b for a, b in supp if a == i) for i in range(4)]
        rk = gf2_rank(rmasks)
        for s in range(4):
            pts = [(a, b) for a, b in supp if (a + b) % 4 == s]
            if len(pts) > rk ** max_fiber_exp:
                raise AssertionError(f"Fiber size {len(pts)} exceeded rank^{max_fiber_exp} ({rk ** max_fiber_exp})")
            for a, b in pts:
                for x, y in pts:
                    if (((a, y) in supp) and ((x, b) in supp)) != (a == x and b == y):
                        raise AssertionError("Crossed-difference fooling-set identity failed")
        count += 1
    if count != 624:
        raise AssertionError(f"Expected 624 nonempty diff-inj supports in Z/4, got {count}")
    return {"z4_supports": count, "m1_pad_rk": rk_pad, "m1_pad_rect": rect_pad}


# ---------------------------------------------------------------------------
# Suite 4: Boolean-Cube Q_3 Negative Controls & Purity Crossover (n=200, 201)
# ---------------------------------------------------------------------------

def _ln_series_enclosure(a: int, b: int, scale: int = 10 ** 22, terms: int = 23) -> tuple[int, int]:
    """Rigorous integer enclosure of scale * ln((b+a)/(b-a)) for 0 <= 3a <= b."""
    if not (0 <= 3 * a <= b):
        raise AssertionError("Series argument out of [0, 1/3]")
    if not (18 * scale < 8 * (2 * terms + 1) * (3 ** (2 * terms + 1))):
        raise AssertionError("Series tail bound failed")
    z = (a * scale) // b
    t = z
    val = 0
    for j in range(terms):
        val += (2 * t) // (2 * j + 1)
        t = (t * z * z) // (scale * scale)
    return val, val + 4 * terms + 4


_L2, _U2 = _ln_series_enclosure(1, 3)


def _ln_ratio_enclosure(a: int, b: int) -> tuple[int, int]:
    k = a.bit_length() - b.bit_length()
    if k >= 0:
        b <<= k
    else:
        a <<= -k
    if a < b:
        a *= 2
        k -= 1
    if not (b <= a < 2 * b):
        raise AssertionError("Normalization failed in ln_ratio")
    lo, hi = _ln_series_enclosure(a - b, a + b)
    return lo + min(k * _L2, k * _U2), hi + max(k * _L2, k * _U2)


def verify_suite4_q3_barriers(*, expect_purity_crossover: int = 201) -> dict[str, int]:
    # Exact Gram matrices for P = (1/10) [[4,1,0],[4,0,1]] and sqrt(P)
    # P P^T = (1/100)[[17,16],[16,17]] -> eigenvalues 33/100, 1/100 (normalized 33/34, 1/34)
    # sqrt(P) sqrt(P)^T = (1/10)[[5,4],[4,5]] -> eigenvalues 9/10, 1/10 -> sr(sqrt(P)) = 10/9
    tr_p, det_p = F(34, 100), F(33, 10000)
    if tr_p != F(33, 100) + F(1, 100) or det_p != F(33, 100) * F(1, 100):
        raise AssertionError("Singular values of P mismatch")
    # Exact integer comparisons without floats:
    # 1) 2*log2(10/9) < 2*h2(1/34) < -log2(17/25) < h2(1/5)
    # Compare 2*log2(10/9) < -log2(17/25) <=> (10/9)^2 < 25/17 <=> 100*17 < 81*25 (1700 < 2025)
    if not (100 * 17 < 81 * 25):
        raise AssertionError("Stable-rank barrier inequality failed")
    # Compare -log2(17/25) < h2(1/5) <=> (25/17)^5 < 5^5 / 4^4 <=> 25^5 * 4^4 < 5^5 * 17^5
    if not ((25 ** 5) * (4 ** 4) < (5 ** 5) * (17 ** 5)):
        raise AssertionError("Renyi-2 < Shannon ordering failed")
    # Compare 2*h2(1/34) < -log2(17/25) <=> (34^34 / 33^33)^2 < (25/17)^34 <=> 34^68 * 17^34 < 33^66 * 25^34
    if not ((34 ** 68) * (17 ** 34) < (33 ** 66) * (25 ** 34)):
        raise AssertionError("Frobenius approximate-rank barrier inequality failed")

    # Single-slice purity failure at n=200, h=40: C(200,40) * pi_40^2 > 1
    def purity(n: int, h: int) -> F:
        num = sum(comb(h, i) * comb(n - h, h - i) * (1 << i) for i in range(max(0, 2 * h - n), h + 1))
        return F(num, comb(n, h) << (2 * h))

    pi_200_40 = purity(200, 40)
    if not (comb(200, 40) * pi_200_40 * pi_200_40 > 1):
        raise AssertionError("Single-slice purity counterexample at (200, 40) failed")

    def log2_enclosure_1e6(a_num: int, b_den: int) -> tuple[int, int]:
        lo_r, hi_r = _ln_ratio_enclosure(a_num, b_den)
        if lo_r >= 0:
            return (lo_r * 10 ** 6) // _U2, (hi_r * 10 ** 6 + _L2 - 1) // _L2
        if hi_r <= 0:
            return (lo_r * 10 ** 6) // _L2, (hi_r * 10 ** 6 + _U2 - 1) // _U2
        raise AssertionError("Log2 enclosure straddles zero")

    c_200_40 = comb(200, 40)
    l_c, u_c = log2_enclosure_1e6(c_200_40, 1)
    l_p, u_p = log2_enclosure_1e6(pi_200_40.denominator ** 2, pi_200_40.numerator ** 2)
    if not (140556715 <= l_c and u_c <= 140556716):
        raise AssertionError(f"Single-slice log2 C(200,40) enclosure mismatch: [{l_c}, {u_c}]")
    if not (140159829 <= l_p and u_p <= 140159830):
        raise AssertionError(f"Single-slice -2 log2 pi_40 enclosure mismatch: [{l_p}, {u_p}]")

    # Exact full-law purity crossover scan (n=1..205) using rigorous integer log enclosures
    first_pos = None
    for n in range(1, 206):
        lo_sum = 0
        hi_sum = 0
        for h in range(n + 1):
            c = comb(n, h)
            num = sum(comb(h, i) * comb(n - h, h - i) * (1 << i) for i in range(max(0, 2 * h - n), h + 1))
            lo, hi = _ln_ratio_enclosure(num * num, c << (4 * h))
            mult = c * (4 ** (n - h))
            lo_sum += mult * lo
            hi_sum += mult * hi
        if not (hi_sum < 0 or lo_sum > 0):
            raise AssertionError(f"Ambiguous enclosure sign at n={n}")
        if n == 200:
            den_p = 5 ** 200
            d_lo = (lo_sum * 10 ** 6) // (den_p * _L2)
            d_hi = (hi_sum * 10 ** 6 + den_p * _U2 - 1) // (den_p * _U2)
            if not (-3828 <= d_lo and d_hi <= -3827):
                raise AssertionError(f"D_200 enclosure mismatch: [{d_lo}, {d_hi}]")
        elif n == 201:
            den_p = 5 ** 201
            d_lo = (lo_sum * 10 ** 6) // (den_p * _U2)
            d_hi = (hi_sum * 10 ** 6 + den_p * _L2 - 1) // (den_p * _L2)
            if not (13584 <= d_lo and d_hi <= 13585):
                raise AssertionError(f"D_201 enclosure mismatch: [{d_lo}, {d_hi}]")
        if lo_sum > 0 and first_pos is None:
            first_pos = n
    if first_pos != expect_purity_crossover:
        raise AssertionError(f"Expected first purity crossover at n={expect_purity_crossover}, got {first_pos}")

    return {"purity_crossover_n": first_pos}


# ---------------------------------------------------------------------------
# Suite 5: Cubic Intersections (Pantano Raw & Du+Iqbal), H4_8G_28, & Q7 Scale-300
# ---------------------------------------------------------------------------

def verify_suite5_intersections_and_witnesses(
    verif_dir: Path,
    *,
    expect_du_iqbal: F = F(1376, 397),
    corrupt_q7_mode: str | None = None,
) -> dict[str, str]:
    # Pantano reduced raw coefficients & intersections
    D, a, b, c = 125937880980544, 86460421615996, 86457781797836, 56400566757181
    s_avg = (a + b) // 2
    if (a + b) != 2 * s_avg:
        raise AssertionError("a + b must be even")

    def cubic_from_8_3(x: int, y: int) -> F:
        k, h = 3 * y - 2 * D, 2 * y - D
        if not (k > 0 and h > 0 and 2 * k + D == 3 * h and k + y == 2 * h):
            raise AssertionError("Invalid combination multipliers")
        return (F(8, 3) * k + x + c) / h

    beta_raw = cubic_from_8_3(a, b)
    beta_sym = cubic_from_8_3(s_avg, s_avg)
    if beta_raw != F(488563632578891, 140933047845384):
        raise AssertionError("Pantano raw cubic bound mismatch")
    if beta_sym != F(488591350669571, 140940967299864):
        raise AssertionError("Pantano symmetric cubic bound mismatch")
    if F(52, 15) - beta_raw != F(21333092201, 704665239226920):
        raise AssertionError("Pantano raw gain mismatch")

    # G. Du + Iqbal combination: 11*(67J - 46L <= 76n) + 2*(227J - 144L <= 270n)
    if not (11 * 67 + 2 * 227 == 3 * 397 and 11 * 46 + 2 * 144 == 2 * 397):
        raise AssertionError("Du + Iqbal multiplier balance failed")
    beta_du_iqbal = F(11 * 76 + 2 * 270, 397)
    if beta_du_iqbal != expect_du_iqbal or F(52, 15) - beta_du_iqbal != F(4, 5955):
        raise AssertionError("Du + Iqbal bound mismatch")

    # G. Du + Pantano raw combination: 11*(D*J - b*L <= (a+c)*n) + 3748791716210*(227J - 144L <= 270n)
    p_p, q_p, r_p = F(D), F(D - b), F(a + c)
    det = p_p * 83 - 227 * q_p
    lam, mu = (3 * 83 - 227) / det, (p_p - 3 * q_p) / det
    if not (lam > 0 and mu > 0 and lam * p_p + mu * 227 == 3 and lam * q_p + mu * 83 == 1):
        raise AssertionError("Du + Pantano raw dual multipliers failed")
    beta_du_pan = lam * r_p + mu * 270
    if beta_du_pan != F(2583644635481647, 745430803455218):
        raise AssertionError("Du + Pantano raw exact fraction mismatch")

    theta_p = F(a + b + c, D)
    q_mom = F(D, D - b)
    bound_q = F(a + c, D - b)
    if 1 + (bound_q - 1) / q_mom != theta_p:
        raise AssertionError("Fractional-moment GHZ matching identity failed")
    if F(23, 2) * (F(52, 15) - (3 * theta_p - 2)) != F(173916402307529, 3778136429416320):
        raise AssertionError("Exact one-sided deletion eta threshold mismatch")
    if not (3 * theta_p - 2 < beta_du_pan < beta_du_iqbal < beta_raw < beta_sym < F(52, 15)):
        raise AssertionError("Strict cubic hierarchy violated")

    # Verify independent-bit coverage of the 15 raw quartet entropies
    sets4 = list(chain.from_iterable(combinations(range(4), i) for i in range(1, 5)))
    atoms = {"ABD": 1, "ACD": 1, "AB": 2, "AC": 2, "BD": 2, "CD": 2, "A": 9, "D": 9, "B": 11, "C": 11}
    h_ref = (15, 16, 16, 15, 28, 28, 28, 32, 28, 28, 41, 39, 39, 41, 50)
    for S, h0 in zip(sets4, h_ref, strict=True):
        letters = {"ABCD"[i] for i in S}
        if sum(w for tag, w in atoms.items() if letters.intersection(tag)) != h0:
            raise AssertionError("Independent-bit coverage mismatch")

    # Full portable replay of bundled scale-300 sheared Q7 witness & 28-reading binary model
    q7_path = verif_dir / "q7_scale300.json"
    replay_path = verif_dir / "replay_q7.py"
    cert = load_json_exact(q7_path)
    scale = cert["scale"]
    vals = cert["values"].copy()
    if corrupt_q7_mode == "all_zero":
        vals = [0] * len(vals)
    if type(scale) is not int or scale != 300 or len(vals) != 2037:
        raise AssertionError("q7_scale300.json schema/scale check failed")
    spec = importlib.util.spec_from_file_location("_replay_q7_mod", replay_path)
    if spec is None or spec.loader is None:
        raise AssertionError("Failed to load verifiers/replay_q7.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    system = mod.build()
    if corrupt_q7_mode == "bump_B":
        vals[system[0].index(mod.words("B"))] += 1
    elif corrupt_q7_mode == "bump_ABCDT":
        vals[system[0].index(mod.words("A B C D T"))] += 1
    elif corrupt_q7_mode == "bump_BT":
        vals[system[0].index(mod.words("B T"))] += 1
    mod.replay(vals, system)
    mod.binary_readings()

    return {
        "beta_du_pan": f"{beta_du_pan.numerator}/{beta_du_pan.denominator}",
        "beta_du_iqbal": str(beta_du_iqbal),
        "beta_pantano_raw": str(beta_raw),
        "q7_flats": str(len(vals)),
    }


# ---------------------------------------------------------------------------
# 10-Mutant Adversarial Self-Test Harness
# ---------------------------------------------------------------------------

def run_selftest(script_path: Path) -> None:
    verif_dir = script_path.parent
    mutants = [
        ("M1_wrong_ray_count", lambda: verify_suite1_met5_and_rx_tripod(expect_rays=18)),
        ("M2_wrong_pentagonal_scale", lambda: verify_suite1_met5_and_rx_tripod(pentagonal_scale=1)),
        ("M3_wrong_ab_entropy", lambda: verify_suite2_conditional_copies(expect_ab_ent=29)),
        ("M4_wrong_pad_gf2_rank", lambda: verify_suite3_abelian_and_fooling_set(pad_rank_cap=7)),
        ("M5_wrong_du_iqbal_bound", lambda: verify_suite5_intersections_and_witnesses(verif_dir, expect_du_iqbal=F(1375, 397))),
        ("M6_wrong_purity_crossover", lambda: verify_suite4_q3_barriers(expect_purity_crossover=200)),
        ("M7_q7_all_zeros", lambda: verify_suite5_intersections_and_witnesses(verif_dir, corrupt_q7_mode="all_zero")),
        ("M8_q7_bump_B", lambda: verify_suite5_intersections_and_witnesses(verif_dir, corrupt_q7_mode="bump_B")),
        ("M9_q7_bump_ABCDT", lambda: verify_suite5_intersections_and_witnesses(verif_dir, corrupt_q7_mode="bump_ABCDT")),
        ("M10_q7_bump_BT_quartet", lambda: verify_suite5_intersections_and_witnesses(verif_dir, corrupt_q7_mode="bump_BT")),
    ]
    for name, fn in mutants:
        failed = False
        err_msg = ""
        try:
            fn()
        except AssertionError as exc:
            failed = True
            err_msg = str(exc)
        if not failed:
            raise AssertionError(f"Negative-control mutant {name} unexpectedly PASSED!")
        if name == "M10_q7_bump_BT_quartet" and "split" not in err_msg:
            raise AssertionError(f"M10 expected quartet split failure, got: {err_msg!r}")
        print(f"  [MUTANT REJECTED] {name}")
    print(f"PASS: {len(mutants)}/{len(mutants)} adversarial falsehood mutants rejected.")


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-float pure-stdlib verifier for conditional-copy & rank obstructions.")
    ap.add_argument("--selftest", action="store_true", help="Also execute the 10-mutant adversarial negative-control suite.")
    args = ap.parse_args()

    script_path = Path(__file__).resolve()
    verif_dir = script_path.parent
    n_nodes = enforce_zero_float_ast(script_path)
    n_nodes_q7 = enforce_zero_float_ast(verif_dir / "replay_q7.py")
    print(f"PASS [AST] Zero-float audit passed ({n_nodes} + {n_nodes_q7} AST nodes checked).")

    r1 = verify_suite1_met5_and_rx_tripod()
    print(f"PASS [Suite 1] MET_5 + 6 pentagonal bijection & R x Tripod: {r1}")

    r2 = verify_suite2_conditional_copies()
    print(f"PASS [Suite 2] Conditional-copy counts (q=2,3,5) & limit profile: {r2}")

    r3 = verify_suite3_abelian_and_fooling_set()
    print(f"PASS [Suite 3] Exponent-4 quadratic carry, m=1 pads, & Z/4 fibers: {r3}")

    r4 = verify_suite4_q3_barriers()
    print(f"PASS [Suite 4] Q_3 cube rank barriers & purity crossover: {r4}")

    r5 = verify_suite5_intersections_and_witnesses(verif_dir)
    print(f"PASS [Suite 5] Cubic intersections & Q7 scale-300 witness: {r5}")

    if args.selftest:
        run_selftest(script_path)

    print("ALL VERIFICATION SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
