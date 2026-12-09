"""Tests for curvedopt. Run: python3 test_curvedopt.py (no dependencies).

1. Values proved in Lean (CurvedContracts/Results/*) are reproduced.
2. On random settings:
   - the chain LIN <= CUR(concave or convex) <= CUR <= MON <= OPT holds;
   - the returned contract really earns the reported value;
   - brute force over (alpha, lam) never beats the optimizer.
3. On random MLRP settings satisfying A1-A3:
   - the proved bound OPT <= (n-1) CUR (`mlrp_gap_upper`) holds;
   - the concave optimum has the structure `thm_mlrp` predicts.
"""

import math
import random
from fractions import Fraction as Fr

from curvedopt import (EXAMPLES, INF, MON, OPT, Setting, _action_eval, _boundary, is_mlrp, optimize,
                       payoff, phi, value_at)

TOL = 1e-9


def close(a, b, tol=TOL):
    return abs(float(a) - float(b)) <= tol * max(1.0, abs(float(b)))


# ---------------------------------------------------------------------------------------------
# 1. Lean-verified values
# ---------------------------------------------------------------------------------------------

def test_ex35():  # ExConvex: ex_convex_values, ex_convex_optimum
    S = EXAMPLES["ex35"]
    r = optimize(S)
    assert close(r.value, Fr(13, 8)) and r.limit is None
    assert close(r.lam, math.log(4), 1e-7) and close(r.alpha, math.log(4) / 40, 1e-7)
    assert all(close(t, v, 1e-7) for t, v in zip(r.payments, [3 / 40, 3 / 8, 63 / 40]))
    assert close(optimize(S, 0, 0).value, Fr(7, 5))
    assert OPT(S) == Fr(17, 10)
    assert close(optimize(S, lam_max=0).value, Fr(7, 5))  # concavity cannot help here (MLRP)


def test_ex36():  # ExConcave: ex_concave_values, ex_concave_curved
    S = EXAMPLES["ex36"]
    r = optimize(S)
    assert close(r.value, Fr(4, 3)) and r.limit == "-inf"
    assert all(close(t, v) for t, v in zip(r.limit_payments, [0, 2 / 3, 2 / 3]))
    assert close(optimize(S, 0, 0).value, 1)
    assert close(optimize(S, lam_min=0).value, 1)          # convex contracts cannot beat linear
    assert MON(S) == Fr(4, 3) and OPT(S) == Fr(3, 2)
    # Example 36 at lam = -3 ln 2 (port_linearShare_le_one_wlog): the best share exceeds 1
    lam = -3 * math.log(2)
    assert close(value_at(S, lam), Fr(254, 191))
    a = _action_eval(S, lam, 1)
    assert a.share * 3 * math.log(2) > 1    # rescaled share * |lam| = alpha = 8192 ln 2/4011


def test_drt_example2():  # PortExample2: CUR = OPT = 5/3, never attained
    S = EXAMPLES["drt2"]
    r = optimize(S)
    assert close(r.value, Fr(5, 3)) and r.limit == "+inf"
    assert all(close(t, v) for t, v in zip(r.limit_payments, [0, 4 / 3]))
    assert OPT(S) == Fr(5, 3)
    for lam in (1.0, 5.0, 10.0):                           # strictly below 5/3 at every finite lam
        assert value_at(S, lam) < 5 / 3 - 1e-12


def test_lottery():  # PortCorollary6: CUR_lotModel = 1, OPT >= 3/2
    S = EXAMPLES["lottery"]
    assert close(optimize(S).value, 1) and OPT(S) >= Fr(3, 2) and is_mlrp(S)


def test_cor28():  # CorTwo: CUR = OPT = 3/4
    S = EXAMPLES["cor28"]
    assert close(optimize(S).value, Fr(3, 4)) and OPT(S) == Fr(3, 4)


# ---------------------------------------------------------------------------------------------
# 2. Random settings
# ---------------------------------------------------------------------------------------------

def random_setting(rng, n, m):
    x = sorted(rng.sample(range(0, 12), m))
    F = []
    for _ in range(n):
        w = [rng.randint(0, 6) for _ in range(m)]
        if sum(w) == 0:
            w[rng.randrange(m)] = 1
        F.append([Fr(v, sum(w)) for v in w])
    c = [Fr(0)] + [Fr(rng.randint(1, 40), 10) for _ in range(n - 1)]
    return Setting(F, x, c)


def brute_force(S, lams, alphas):
    best = -INF
    for lam in lams:
        ph = [phi(lam, y) for y in S.xf]
        for al in alphas:
            best = max(best, payoff(S, [al * p for p in ph]))
    return best


def test_random_chain_and_bruteforce():
    rng = random.Random(1)
    for trial in range(40):
        S = random_setting(rng, rng.randint(2, 4), rng.randint(2, 4))
        cur, conc, conv, lin = (optimize(S), optimize(S, lam_max=0), optimize(S, lam_min=0),
                                optimize(S, 0, 0))
        mon, opt = MON(S), OPT(S)
        eps = 1e-9
        assert lin.value <= conc.value + eps and lin.value <= conv.value + eps
        assert max(conc.value, conv.value) <= cur.value + eps
        assert cur.value <= float(mon) + 1e-7 and mon <= opt
        if cur.action is not None:                     # the returned contract earns the value
            assert close(payoff(S, cur.payments), cur.value, 1e-7), (trial, cur)
        if trial < 12:                                 # brute force never beats the optimizer
            lams = [k / 4 for k in range(-40, 41)]
            alphas = [10 ** (k / 40) for k in range(-160, 81)] + [0.0]
            assert brute_force(S, lams, alphas) <= cur.value + 1e-6


# ---------------------------------------------------------------------------------------------
# 3. MLRP settings (A1-A3): the proved gap bound and the concave structure
# ---------------------------------------------------------------------------------------------

def random_mlrp_setting(rng, n, m):
    x = sorted(rng.sample(range(0, 12), m))
    b = [rng.randint(1, 5) for _ in range(m)]
    ratios = sorted(rng.sample(range(1, 9), n))       # F_a,j ~ b_j r_a^j: TP2 in (a, j)
    F = []
    for r in ratios:
        w = [b[j] * r ** j for j in range(m)]
        F.append([Fr(v, sum(w)) for v in w])
    c = sorted(rng.sample(range(1, 60), n - 1))
    return Setting(F, x, [Fr(0)] + [Fr(v, 10) for v in c])


def satisfies_A123(S):
    R = S.R
    if len(set(R)) < S.n or any(R[a] < R[b] and not S.c[a] < S.c[b]
                                for a in range(S.n) for b in range(S.n)):
        return False
    W = [R[a] - S.c[a] for a in range(S.n)]
    return W.count(max(W)) == 1 and min(S.c) == 0


def test_mlrp_gap_and_concave_structure():
    rng = random.Random(7)
    checked = 0
    while checked < 30:
        S = random_mlrp_setting(rng, rng.randint(2, 4), rng.randint(2, 4))
        if not (is_mlrp(S) and satisfies_A123(S)):
            continue
        checked += 1
        cur = optimize(S)
        assert float(OPT(S)) <= (S.n - 1) * cur.value + 1e-7          # mlrp_gap_upper
        # thm_mlrp: on Lambda_a each action's value is non-decreasing in lam, so the best concave
        # value is max over a of U_a at the largest feasible lam <= 0.
        conc = optimize(S, lam_max=0)
        best = -INF
        for a in range(S.n):
            lams = [0.0] + [-(10 ** (k / 20)) for k in range(-80, 41)]
            k = next((i for i, l in enumerate(lams) if _action_eval(S, l, a).feasible), None)
            if k is not None:
                top = lams[k] if k == 0 else _boundary(S, a, lams[k - 1], lams[k])
                best = max(best, _action_eval(S, top, a).utility)
        assert best <= conc.value + 1e-9 and conc.value <= best + 1e-6


if __name__ == "__main__":
    tests = [v for k, v in sorted(globals().items()) if k.startswith("test_")]
    for t in tests:
        t()
        print(f"ok  {t.__name__}")
    print(f"{len(tests)} tests passed")
