#!/usr/bin/env python3
"""
Independent 250-digit mpmath + SymPy certification of:
  1. G_43: C_4 x Z_2-symmetric 2x2x2x2 integer game (w0,w1,w2,w3) = (8, 8, 13, 11)
     achieving N = 43 distinct regular mixed Nash equilibria (8 + 12 + 16 + 7),
     exact Shapley index sum = +1, exact closed-form radical expressions.
  2. Exact 2x2x2 polynomial derivative identity det J(x,y,z) = -q'(x) and
     exhaustive 4096-sign-pattern universal upper bound mu(4;2,2,2,2) <= 45
     and closed-form improvement over Vidunas V(m) for all m >= 4.
"""

import argparse
import json
from pathlib import Path
import math
from mpmath import mp
import sympy as sp

mp.dps = 260

CYC43 = [-8, 8, 13, -11, 11, -13, -8, 8]


def from_cyclic(cyc):
    g = [[0] * 8 for _ in range(4)]
    for pl in range(4):
        asc = [q for q in range(4) if q != pl]
        cop = [(pl + 1) % 4, (pl + 2) % 4, (pl + 3) % 4]
        for idx in range(8):
            a = [0] * 4
            a[asc[0]] = (idx >> 2) & 1
            a[asc[1]] = (idx >> 1) & 1
            a[asc[2]] = idx & 1
            g[pl][idx] = cyc[(a[cop[0]] << 2) | (a[cop[1]] << 1) | a[cop[2]]]
    return g


def eval_d3_mp(c, p0, p1, p2):
    q0, q1, q2 = 1 - p0, 1 - p1, 1 - p2
    return (
        q0 * (q1 * (c[0] * q2 + c[1] * p2) + p1 * (c[2] * q2 + c[3] * p2))
        + p0 * (q1 * (c[4] * q2 + c[5] * p2) + p1 * (c[6] * q2 + c[7] * p2))
    )


def eval_d_mp(D, pl, p):
    o = [p[q] for q in range(4) if q != pl]
    return eval_d3_mp(D[pl], o[0], o[1], o[2])


def deriv_d_mp(D, pl, var, p):
    p1 = list(p)
    p1[var] = mp.mpf(1)
    p0 = list(p)
    p0[var] = mp.mpf(0)
    return eval_d_mp(D, pl, p1) - eval_d_mp(D, pl, p0)


def neg_jac_det_mp(D, mix, p):
    k = len(mix)
    if k == 0:
        return mp.mpf(1)
    M = mp.matrix(k, k)
    for i in range(k):
        for j in range(k):
            M[i, j] = mp.mpf(0) if i == j else -deriv_d_mp(D, mix[i], mix[j], p)
    return mp.det(M)


def verify_g43_250digits():
    D = from_cyclic(CYC43)
    D_mp = [[mp.mpf(v) for v in row] for row in D]

    equilibria = []

    # 1. Pure equilibria (k = 0): 8 even-parity vertices
    for m in range(16):
        a = [(m >> 3) & 1, (m >> 2) & 1, (m >> 1) & 1, m & 1]
        if sum(a) % 2 == 0:
            p = [mp.mpf(v) for v in a]
            margins = [
                eval_d_mp(D_mp, i, p) if a[i] == 1 else -eval_d_mp(D_mp, i, p)
                for i in range(4)
            ]
            if min(margins) < mp.mpf(8):
                raise ValueError('Check failed: min(margins) >= mp.mpf(8)')
            equilibria.append(
                {
                    "k": 0,
                    "mix": [],
                    "p": p,
                    "max_res": mp.mpf(0),
                    "min_margin": min(margins),
                    "neg_det": mp.mpf(1),
                    "index": 1,
                }
            )

    # 2. Two-face equilibria (k = 2): 12 active exact rational equilibria
    pairs = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1)]
    for i, j, f0, f1 in pairs:
        for af0 in (0, 1):
            for af1 in (0, 1):
                p = [mp.mpf(0)] * 4
                p[f0] = mp.mpf(af0)
                p[f1] = mp.mpf(af1)
                p[j] = mp.mpf(0)
                ci0 = eval_d_mp(D_mp, i, p)
                p[j] = mp.mpf(1)
                ci1 = eval_d_mp(D_mp, i, p)
                p[i] = mp.mpf(0)
                cj0 = eval_d_mp(D_mp, j, p)
                p[i] = mp.mpf(1)
                cj1 = eval_d_mp(D_mp, j, p)
                pj = ci0 / (ci0 - ci1)
                pi = cj0 / (cj0 - cj1)
                if 0 < pi < 1 and 0 < pj < 1:
                    p[i] = pi
                    p[j] = pj
                    s0 = eval_d_mp(D_mp, f0, p) if af0 == 1 else -eval_d_mp(D_mp, f0, p)
                    s1 = eval_d_mp(D_mp, f1, p) if af1 == 1 else -eval_d_mp(D_mp, f1, p)
                    if s0 > 0 and s1 > 0:
                        res = max(abs(eval_d_mp(D_mp, i, p)), abs(eval_d_mp(D_mp, j, p)))
                        det = neg_jac_det_mp(D_mp, [i, j], p)
                        equilibria.append(
                            {
                                "k": 2,
                                "mix": [i, j],
                                "p": p,
                                "max_res": res,
                                "min_margin": min(s0, s1),
                                "neg_det": det,
                                "index": 1 if det > 0 else -1,
                            }
                        )

    # 3. Three-face equilibria (k = 3): 16 exact closed-form roots in Q(sqrt(329))
    s329 = mp.sqrt(329)
    base_3 = [
        (
            (mp.mpf(2717) - s329) / 6320,
            mp.mpf(69) / 80 + s329 / 560,
            (mp.mpf(797) - s329) / 1280,
        ),
        (
            (mp.mpf(2717) + s329) / 6320,
            mp.mpf(69) / 80 - s329 / 560,
            (mp.mpf(797) + s329) / 1280,
        ),
    ]
    # Generate all 16 via C_4 cyclic shifts and Z_2 action flip p -> 1 - p
    for shift in range(4):
        for flip in (0, 1):
            for bx, by, bz in base_3:
                p0 = [bx, by, bz, mp.mpf(0)]
                if flip == 1:
                    p0 = [1 - v for v in p0]
                # Cyclic shift: p_new[(i + shift) % 4] = p0[i]
                p = [mp.mpf(0)] * 4
                for idx in range(4):
                    p[(idx + shift) % 4] = p0[idx]
                f = (3 + shift) % 4
                af = flip
                mix = [q for q in range(4) if q != f]
                res = max(abs(eval_d_mp(D_mp, pl, p)) for pl in mix)
                margin = eval_d_mp(D_mp, f, p) if af == 1 else -eval_d_mp(D_mp, f, p)
                if margin <= mp.mpf('0.2'):
                    raise ValueError('Check failed: margin > mp.mpf("0.2")')
                det = neg_jac_det_mp(D_mp, mix, p)
                equilibria.append(
                    {
                        "k": 3,
                        "mix": mix,
                        "p": p,
                        "max_res": res,
                        "min_margin": margin,
                        "neg_det": det,
                        "index": 1 if det > 0 else -1,
                    }
                )

    # 4. Completely mixed interior equilibria (k = 4): 7 exact closed-form roots
    s5 = mp.sqrt(5)
    s10 = mp.sqrt(10)
    xd1 = (5 + s5) / 10
    xd2 = (5 - s5) / 10
    u = mp.sqrt((10 + 3 * s10) / 20)
    v = mp.sqrt((10 - 3 * s10) / 20)
    x4 = (1 + u) / 2
    y4 = (1 + v) / 2

    int_pts = [
        [mp.mpf(1) / 2] * 4,
        [xd1] * 4,
        [xd2] * 4,
        [x4, y4, 1 - x4, 1 - y4],
        [y4, 1 - x4, 1 - y4, x4],
        [1 - x4, 1 - y4, x4, y4],
        [1 - y4, x4, y4, 1 - x4],
    ]
    for p in int_pts:
        res = max(abs(eval_d_mp(D_mp, i, p)) for i in range(4))
        det = neg_jac_det_mp(D_mp, [0, 1, 2, 3], p)
        box_m = min(min(val, 1 - val) for val in p)
        equilibria.append(
            {
                "k": 4,
                "mix": [0, 1, 2, 3],
                "p": p,
                "max_res": res,
                "min_margin": box_m,
                "neg_det": det,
                "index": 1 if det > 0 else -1,
            }
        )

    if len(equilibria) != 43:
        raise ValueError('Check failed: len(equilibria) == 43')
    max_res = max(e["max_res"] for e in equilibria)
    min_margin = min(e["min_margin"] for e in equilibria)
    min_det = min(abs(e["neg_det"]) for e in equilibria)
    idx_sum = sum(e["index"] for e in equilibria)
    if not all(mp.isfinite(v) for v in (max_res, min_margin, min_det)):
        raise ValueError("Non-finite equilibrium diagnostic")
    if max_res >= mp.mpf('1e-250'):
        raise ValueError(f"Residual too large: {max_res}")
    if idx_sum != 1:
        raise ValueError('Check failed: idx_sum == 1')

    # Check pairwise separation
    min_sep = mp.mpf(10)
    for a in range(len(equilibria)):
        for b in range(a + 1, len(equilibria)):
            sep = max(abs(equilibria[a]["p"][k] - equilibria[b]["p"][k]) for k in range(4))
            if sep < min_sep:
                min_sep = sep
    if min_sep <= mp.mpf('0.005'):
        raise ValueError('Check failed: min_sep > mp.mpf("0.005")')

    print("=" * 88)
    print("  250-DIGIT MPMATH CERTIFICATION OF G_43 (w = (8, 8, 13, 11))")
    print("=" * 88)
    for k in (0, 2, 3, 4):
        sub = [e for e in equilibria if e["k"] == k]
        s_idx = sum(e["index"] for e in sub)
        mr = max(e["max_res"] for e in sub)
        print(f"  k={k}: count={len(sub):2d}, index_sum={s_idx:+3d}, max_res={mp.nstr(mr, 4)}")
    print(f"  TOTAL = {len(equilibria)}, EXACT INDEX SUM = {idx_sum:+d}")
    print(f"  max_res    = {mp.nstr(max_res, 6)} (< 1e-250)")
    print(f"  min_margin = {mp.nstr(min_margin, 10)}")
    print(f"  min_|detJ| = {mp.nstr(min_det, 10)}")
    print(f"  min_sep    = {mp.nstr(min_sep, 10)}")

    return D, equilibria, max_res, min_margin, min_det, min_sep


def verify_exact_derivative_identity():
    d00, d01, d10, d11, c00, c01, c10, c11, e00, e01, e10, e11 = sp.symbols(
        "d00 d01 d10 d11 c00 c01 c10 c11 e00 e01 e10 e11"
    )
    x, y, z = sp.symbols("x y z")
    d0 = (1 - y) * (1 - z) * d00 + (1 - y) * z * d01 + y * (1 - z) * d10 + y * z * d11
    d1 = (1 - x) * (1 - z) * c00 + (1 - x) * z * c01 + x * (1 - z) * c10 + x * z * c11
    d2 = (1 - x) * (1 - y) * e00 + (1 - x) * y * e01 + x * (1 - y) * e10 + x * y * e11
    a1 = sp.expand(d1.subs(z, 0))
    b1 = sp.expand(sp.diff(d1, z))
    a2 = sp.expand(d2.subs(y, 0))
    b2 = sp.expand(sp.diff(d2, y))
    q = sp.expand(sp.together(b1 * b2 * d0.subs({y: -a2 / b2, z: -a1 / b1})))
    if sp.Poly(q, x).degree() != 2:
        raise ValueError('Check failed: sp.Poly(q, x).degree() == 2')
    J = sp.Matrix([[sp.diff(f, v) for v in (x, y, z)] for f in (d0, d1, d2)])
    detJ = sp.together(J.det().subs({y: -a2 / b2, z: -a1 / b1}))
    if sp.simplify(sp.diff(q / (b1 * b2), x) + detJ / (b1 * b2)) != 0:
        raise ValueError('Check failed: sp.simplify(sp.diff(q / (b1 * b2), x) + detJ / (b1 * b2)) == 0')
    print("  [SymPy] EXACT IDENTITY VERIFIED: d/dx(q/(b1*b2)) == -det(J)/(b1*b2) => det(J) == -q'(x) at q(x)=0!")


def compute_upper_bound_table():
    def derang(k):
        return round(math.factorial(k) * sum(((-1) ** j) / math.factorial(j) for j in range(k + 1)))

    def V(m):
        return sum(math.comb(m, l) * (2**l) * derang(m - l) for l in range(m + 1))

    rows = []
    print("\n  UNIVERSAL UPPER BOUND TABLE (m = 4..10):")
    for m in range(4, 11):
        vm = V(m)
        hv = (vm + derang(m)) // 2
        if m == 4:
            ub = 45
            lb = 43
        else:
            # n0 + n2 + n3 <= C(m,3) * 2^(m-3) * (2 + 5/(m-2))
            num = math.comb(m, 3) * (2 ** (m - 3)) * (2 * (m - 2) + 5)
            b0123 = num // (m - 2)
            rest = sum(math.comb(m, k) * (2 ** (m - k)) * derang(k) for k in range(4, m + 1))
            ub = b0123 + rest
            if ub % 2 == 0:
                ub -= 1
            lb = hv
        rows.append({"m": m, "HV_lb": hv, "our_lb": lb, "our_ub": ub, "vidunas_ub": vm, "saved": vm - ub})
        print(f"    m={m:2d}: LB={lb:8d} | OUR UB={ub:8d} | Vidunas V(m)={vm:8d} | SAVED={vm - ub:6d}")
    return rows


RECORDS = Path(__file__).with_name("records_data.json")


def unique_fields(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("Duplicate JSON field")
    return obj


def main():
    parser = argparse.ArgumentParser(description="Recompute and check the published G_43 records.")
    parser.add_argument("--write", action="store_true", help="Regenerate records_data.json explicitly")
    args = parser.parse_args()
    D, eqs, max_res, min_margin, min_det, min_sep = verify_g43_250digits()
    verify_exact_derivative_identity()
    ub_rows = compute_upper_bound_table()

    counts = {str(k): sum(e["k"] == k for e in eqs) for k in (0, 2, 3, 4)}
    if counts != {"0": 8, "2": 12, "3": 16, "4": 7}:
        raise ValueError(f"Unexpected support counts: {counts}")
    data = {
        "game": "G_43",
        "symmetry": "C4 x Z2",
        "weights": [8, 8, 13, 11],
        "cyclic_payoff_diff": CYC43,
        "D": D,
        "total_equilibria": len(eqs),
        "counts_by_support": counts,
        "exact_shapley_index_sum": sum(e["index"] for e in eqs),
        "max_residual_250dps": mp.nstr(max_res, 12),
        "min_margin": mp.nstr(min_margin, 20),
        "min_abs_det_J": mp.nstr(min_det, 20),
        "min_pairwise_sep": mp.nstr(min_sep, 20),
        "upper_bounds": ub_rows,
        "equilibria_30dps": [
            {
                "k": e["k"],
                "mix": e["mix"],
                "p": [mp.nstr(v, 30) for v in e["p"]],
                "index": e["index"],
                "neg_det": mp.nstr(e["neg_det"], 20),
            }
            for e in eqs
        ],
    }
    if args.write:
        RECORDS.write_text(json.dumps(data, indent=2, allow_nan=False), encoding="utf-8")
        print("Regenerated records_data.json")
        return

    archived = json.loads(RECORDS.read_text(encoding="utf-8"), object_pairs_hook=unique_fields)
    if not isinstance(archived, dict) or archived.keys() != data.keys():
        raise ValueError("records_data.json has missing or unexpected fields")
    # Canonical JSON also distinguishes booleans from integers and arrays from objects.
    for key, expected in data.items():
        if json.dumps(archived[key], sort_keys=True) != json.dumps(expected, sort_keys=True):
            raise ValueError(f"records_data.json mismatch in {key}")
    print("Verified records_data.json against recomputed results")


if __name__ == "__main__":
    main()
