"""Best curved contract t_j = alpha * phi_lam(x_j), with phi_lam(y) = (e^{lam y} - 1)/lam.

Given a hidden-action setting (laws F, rewards x, costs c), compute the best curved contract over
any curvature range [lam_min, lam_max], for example lam <= 0 (concave contracts with diminishing
returns). The comparison values LIN, MON and OPT are computed exactly by linear programming.

The algorithm rests on facts proved in the Lean library `CurvedContracts`; see
`CURVED_FINDINGS.md`. The Python code itself is not verified; `test_curvedopt.py` checks it
against values that Lean proves.

1. **Fixed lam** (`eq_payment_value`, `minCurvedShare_eq_sup_of_strictMono`). The best contract
   with curvature lam earns
       max over actions a implementable at lam of  R_a - alpha_a(lam) * Phi_a(lam),
   where Phi_a(lam) = E_a[phi_lam(x)], and alpha_a(lam) is the least share that makes a a best
   response, max over rivals b with Phi_b < Phi_a of (c_a - c_b)/(Phi_a - Phi_b). The cost is
   O(n^2) per lam. The share alpha is NOT capped at 1 (`port_linearShare_le_one_wlog` is false).
   Ties go to the principal, as in DRT.
2. **Scale invariance.** Multiplying every Phi_a by k > 0 leaves the value unchanged, since alpha
   absorbs k. The code therefore works with rescaled transfers that never overflow, even at
   lam = +-1e6.
3. **Over lam** (`thm_finite`, `prop_usc`).
   - Each set Lambda_a = {lam : a implementable} is a union of at most (m-2)C(n,2)+1 closed
     intervals.
   - On each interval the value of a is a continuous function of lam.
   - The code scans a log-plus-uniform grid, locates every interval endpoint by bisection,
     maximizes inside each interval by golden-section search, and searches for intervals too
     thin for the grid (near misses of the feasibility margin).
4. **Limits** (`prop_extreme_*`, `cor_candidates`, `prop_limits`). The supremum may be reached
   only as lam -> +-inf (`prop_usc_not_attained`; DRT Example 2):
   - as lam -> +inf the contracts tend to a bonus on the top reward;
   - as lam -> -inf they tend to a flat bonus on every positive reward.
   Both are reported.

**Concave contracts** (`lam_max = 0`) have diminishing returns and are capped: t_j < alpha/|lam|
(`prop_phi_e`). Under MLRP (`thm_mlrp`) each action's value is non-decreasing in lam on
Lambda_a. So with lam <= 0, an action that a linear contract implements is best served by
lam = 0, and concavity can help only by making implementable an action that linear contracts
cannot implement. Without MLRP, concave contracts can beat every convex one (main.tex
Example 36).
"""

from __future__ import annotations

import math
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Optional, Sequence

INF = math.inf


# ---------------------------------------------------------------------------------------------
# Settings
# ---------------------------------------------------------------------------------------------

def _frac(v) -> Fraction:
    if isinstance(v, Fraction):
        return v
    if isinstance(v, (int, str)):
        return Fraction(v)
    return Fraction(v).limit_denominator(10**12)


@dataclass
class Setting:
    """n actions, m outcomes. `F[a][j]` is the probability of outcome j under action a, `x[j]` >= 0 the
    principal's reward, and `c[a]` >= 0 the agent's cost. Inputs may be ints, floats, Fractions or
    strings such as "1/4"; the LPs are solved exactly in rationals."""

    F: list
    x: list
    c: list
    name: str = ""

    def __post_init__(self):
        self.F = [[_frac(p) for p in row] for row in self.F]
        self.x = [_frac(v) for v in self.x]
        self.c = [_frac(v) for v in self.c]
        n, m = len(self.F), len(self.x)
        if n == 0 or m == 0 or any(len(r) != m for r in self.F) or len(self.c) != n:
            raise ValueError("shapes: F is n x m, x has m entries, c has n entries")
        for r in self.F:
            if any(p < 0 for p in r) or sum(r) != 1:
                raise ValueError(f"each law must be a probability vector, got {r}")
        if any(v < 0 for v in self.x) or any(v < 0 for v in self.c):
            raise ValueError("rewards and costs must be nonnegative")
        self.R = [sum(p * v for p, v in zip(r, self.x)) for r in self.F]
        self.Ff = [[float(p) for p in r] for r in self.F]
        self.xf = [float(v) for v in self.x]
        self.cf = [float(v) for v in self.c]
        self.Rf = [float(v) for v in self.R]
        self.xmax = max(self.xf)
        vals = sorted(set(self.xf))
        gaps = [b - a for a, b in zip(vals, vals[1:])]
        pos = [v for v in vals if v > 0]
        # lam-scales beyond which phi_lam has converged to its +inf / -inf limit (e^{-60} ~ 1e-26)
        self.lam_far_pos = 60.0 / min(gaps) if gaps else 60.0 / max(self.xmax, 1.0)
        self.lam_far_neg = -60.0 / min(pos) if pos else -60.0

    @property
    def n(self) -> int:
        return len(self.F)

    @property
    def m(self) -> int:
        return len(self.x)


# ---------------------------------------------------------------------------------------------
# phi and the (rescaled) transfers Phi_a(lam)
# ---------------------------------------------------------------------------------------------

def phi(lam: float, y: float) -> float:
    """phi_lam(y) = (e^{lam y} - 1)/lam, and phi_0(y) = y."""
    return y if lam == 0.0 else math.expm1(lam * y) / lam


def _scaled_phi(S: Setting, lam: float):
    """Return (v, log k) with v_j = k * phi_lam(x_j) for some k > 0 chosen so v never overflows."""
    if lam == 0.0 or S.xmax == 0.0:
        return list(S.xf), 0.0
    if abs(lam) * S.xmax <= 1.0:
        return [math.expm1(lam * y) / lam for y in S.xf], 0.0
    if lam > 0:  # k = lam e^{-lam xmax}
        e0 = math.exp(-lam * S.xmax)
        return [math.exp(lam * (y - S.xmax)) - e0 for y in S.xf], math.log(lam) - lam * S.xmax
    return [-math.expm1(lam * y) for y in S.xf], math.log(-lam)  # k = |lam|


def _limit_phi(S: Setting, side: str):
    """The rescaled phi in the limit lam -> +inf (top-reward bonus) or -inf (positive-reward bonus)."""
    if side == "+inf":
        return [1.0 if y == S.xmax else 0.0 for y in S.xf]
    return [1.0 if y > 0 else 0.0 for y in S.xf]


def _transfers(S: Setting, v):
    return [sum(p * vj for p, vj in zip(row, v)) for row in S.Ff]


# ---------------------------------------------------------------------------------------------
# The fixed-lam problem
# ---------------------------------------------------------------------------------------------

@dataclass
class _ActionAt:
    feasible: bool
    share: float      # least share (rescaled) making the action a participating best response
    upper: float      # largest such share (rescaled; inf if unbounded)
    utility: float    # principal's value R_a - share * Phi_a  (-inf if infeasible)
    margin: float     # relative slack of the share interval; >= 0 iff feasible


def _actions_at(S: Setting, Phi: Sequence[float]) -> list:
    c, R = S.cf, S.Rf
    scale = max(max(abs(p) for p in Phi), 1e-300)
    tolP = 1e-13 * scale
    tolc = 1e-12 * max(1.0, max(c))
    out = []
    for a in range(S.n):
        lo, hi, ok = 0.0, INF, True
        Pa = Phi[a]
        if Pa > tolP:
            lo = c[a] / Pa                       # participation: the outside option pays 0
        elif c[a] > tolc:
            ok = False
        for b in range(S.n):
            if b == a:
                continue
            d, dc = Pa - Phi[b], c[a] - c[b]
            if d > tolP:
                lo = max(lo, dc / d)
            elif d < -tolP:
                hi = min(hi, -dc / -d)
            elif dc > tolc:
                ok = False                       # same transfer, strictly cheaper rival
        if not ok:
            out.append(_ActionAt(False, lo, hi, -INF, -1.0))
            continue
        margin = 1.0 if hi == INF else (hi - lo) / (abs(hi) + abs(lo) + 1e-300)
        feas = margin >= -1e-12
        out.append(_ActionAt(feas, lo, hi, R[a] - lo * Pa if feas else -INF, margin))
    return out


def _action_eval(S: Setting, lam: float, a: int) -> _ActionAt:
    return _actions_at(S, _transfers(S, _scaled_phi(S, lam)[0]))[a]


def value_at(S: Setting, lam: float) -> float:
    """CUR_lam: the best payoff of a curved contract with curvature lam (ties to the principal)."""
    acts = _actions_at(S, _transfers(S, _scaled_phi(S, lam)[0]))
    best = max(x.utility for x in acts)
    return max(best, 0.0) if best == -INF else best


# ---------------------------------------------------------------------------------------------
# Payoff of an arbitrary contract (DRT/atlas convention), used to double-check the output
# ---------------------------------------------------------------------------------------------

def payoff(S: Setting, t: Sequence[float], tol: float = 1e-9) -> float:
    """Principal's payoff from contract t: the agent best-responds (ties within tol go to the
    principal) if that gives utility >= 0; otherwise the agent refuses and the payoff is 0."""
    pay = [sum(p * tj for p, tj in zip(row, t)) for row in S.Ff]
    u = [pay[a] - S.cf[a] for a in range(S.n)]
    umax = max(u)
    if umax < -tol:
        return 0.0
    scale = tol * max(1.0, max(abs(v) for v in pay))
    return max(S.Rf[a] - pay[a] for a in range(S.n) if u[a] >= umax - scale)


# ---------------------------------------------------------------------------------------------
# One-dimensional search helpers
# ---------------------------------------------------------------------------------------------

def _golden_max(f, l: float, r: float, iters: int = 90):
    """Maximize f on [l, r] (golden section); returns the best point seen, endpoints included."""
    best = max(((f(l), l), (f(r), r)))
    g = (math.sqrt(5) - 1) / 2
    a, b = l, r
    x1, x2 = b - g * (b - a), a + g * (b - a)
    f1, f2 = f(x1), f(x2)
    for _ in range(iters):
        best = max(best, (f1, x1), (f2, x2))
        if f1 < f2:
            a, x1, f1 = x1, x2, f2
            x2 = a + g * (b - a)
            f2 = f(x2)
        else:
            b, x2, f2 = x2, x1, f1
            x1 = b - g * (b - a)
            f1 = f(x1)
        if b - a <= 1e-15 * max(1.0, abs(a), abs(b)):
            break
    return max(best, (f1, x1), (f2, x2))[1]


def _boundary(S: Setting, a: int, bad: float, good: float, iters: int = 100) -> float:
    """Bisect between an infeasible and a feasible lam; return a feasible lam at the boundary."""
    for _ in range(iters):
        mid = (bad + good) / 2
        if mid in (bad, good):
            break
        if _action_eval(S, mid, a).feasible:
            good = mid
        else:
            bad = mid
    return good


def _grid(lo: float, hi: float, S: Setting, N: int) -> list:
    if lo == hi:
        return [lo]
    tiny = 1e-4 / max(S.xmax, 1e-12)
    pts = {lo, hi}
    if lo <= 0.0 <= hi:
        pts.add(0.0)
    for sign in (1.0, -1.0):
        a, b = (max(lo, tiny), hi) if sign > 0 else (max(-hi, tiny), -lo)
        if b > a:
            k = N // 2
            pts.update(sign * a * (b / a) ** (i / (k - 1)) for i in range(k))
    pts.update(lo + (hi - lo) * i / (N - 1) for i in range(N))
    return sorted(p for p in pts if lo <= p <= hi)


# ---------------------------------------------------------------------------------------------
# The optimizer
# ---------------------------------------------------------------------------------------------

@dataclass
class CurvedContract:
    value: float                 # principal's payoff (supremum over the range)
    lam: float                   # curvature attaining it (or a very large |lam| if `limit` is set)
    log_alpha: float             # log of the share alpha (alpha itself can under/overflow)
    action: Optional[int]        # the implemented action (None: the agent refuses everything)
    payments: list               # t_j = alpha * phi_lam(x_j)
    limit: Optional[str] = None  # '+inf' / '-inf': the value is approached only as lam -> limit
    limit_payments: Optional[list] = None   # the limiting contract (top bonus / flat bonus)
    lam_range: tuple = (-INF, INF)

    @property
    def alpha(self) -> float:
        try:
            return math.exp(self.log_alpha)
        except OverflowError:
            return INF

    def __str__(self) -> str:
        fmt = lambda v: ", ".join(f"{p:.6g}" for p in v)
        lines = [f"value {self.value:.10g}  (lam in [{self.lam_range[0]:g}, {self.lam_range[1]:g}])"]
        if self.action is None:
            lines.append("no action can be implemented; the agent refuses")
            return "\n".join(lines)
        if self.log_alpha == -INF:
            lines.append(f"the zero contract (alpha = 0, any lam), implementing action {self.action}")
            return "\n".join(lines)
        if self.limit:
            lines.append(f"supremum approached as lam -> {self.limit}; limiting contract "
                         f"t = ({fmt(self.limit_payments)}) implements action {self.action}")
            lines.append(f"a curved contract within ~1e-12 of it: lam = {self.lam:.6g}, "
                         f"t = ({fmt(self.payments)})")
        else:
            lines.append(f"attained at lam = {self.lam:.10g}, alpha = {self.alpha:.10g}, "
                         f"implementing action {self.action}")
            lines.append(f"payments t = ({fmt(self.payments)})")
        return "\n".join(lines)


def optimize(S: Setting, lam_min: float = -INF, lam_max: float = INF,
             grid: int = 2001) -> CurvedContract:
    """Best curved contract with curvature lam in [lam_min, lam_max] and any share alpha >= 0.
    Use lam_max = 0 for concave contracts (diminishing returns), lam_min = 0 for convex ones."""
    if lam_min > lam_max:
        raise ValueError("empty curvature range")
    lo = max(lam_min, S.lam_far_neg)
    hi = min(lam_max, S.lam_far_pos)
    if lo > hi:  # the whole range lies beyond the limit scale on one side
        lo = hi = lam_min if lam_min > S.lam_far_pos else lam_max
    lams = _grid(lo, hi, S, grid)
    rows = [_actions_at(S, _transfers(S, _scaled_phi(S, l)[0])) for l in lams]
    K = len(lams)
    cands = set(lams)
    for a in range(S.n):
        U = lambda l, a=a: _action_eval(S, l, a).utility
        feas = [rows[i][a].feasible for i in range(K)]
        i = 0
        while i < K:                                   # every run of feasible grid points
            if not feas[i]:
                i += 1
                continue
            j = i
            while j + 1 < K and feas[j + 1]:
                j += 1
            L = _boundary(S, a, lams[i - 1], lams[i]) if i > 0 else lams[i]
            Rr = _boundary(S, a, lams[j + 1], lams[j]) if j < K - 1 else lams[j]
            k = max(range(i, j + 1), key=lambda t: rows[t][a].utility)
            cands.update((L, Rr, _golden_max(U, lams[k - 1] if k > i else L,
                                             lams[k + 1] if k < j else Rr)))
            i = j + 1
        marg = [rows[i][a].margin for i in range(K)]   # near misses: intervals thinner than the grid
        for i in range(1, K - 1):
            if not feas[i] and marg[i] > -0.2 and marg[i] >= marg[i - 1] and marg[i] >= marg[i + 1]:
                M = lambda l, a=a: _action_eval(S, l, a).margin
                l0 = _golden_max(M, lams[i - 1], lams[i + 1])
                if _action_eval(S, l0, a).feasible:
                    L = _boundary(S, a, lams[i - 1], l0)
                    Rr = _boundary(S, a, lams[i + 1], l0)
                    cands.update((L, Rr, _golden_max(U, L, Rr)))
    found = []
    for l in cands:
        v, logk = _scaled_phi(S, l)
        acts = _actions_at(S, _transfers(S, v))
        a = max(range(S.n), key=lambda b: acts[b].utility)
        if acts[a].feasible:
            found.append((acts[a].utility, l, a, acts[a].share, v, logk))
    if not found:
        return CurvedContract(0.0, 0.0, -INF, None, [0.0] * S.m, lam_range=(lam_min, lam_max))
    vmax = max(f[0] for f in found)
    # among (numerical) ties prefer the least curvature, i.e. the simplest contract
    val, l, a, share, v, logk = min((f for f in found if f[0] >= vmax - 1e-12 * max(1.0, abs(vmax))),
                                    key=lambda f: (abs(f[1]), f[1]))
    res = CurvedContract(val, l, (math.log(share) if share > 0 else -INF) + logk, a,
                         [share * vj for vj in v], lam_range=(lam_min, lam_max))
    for side, far, bound in (("+inf", S.lam_far_pos, lam_max), ("-inf", S.lam_far_neg, lam_min)):
        # the sup is reached (to within ~1e-12) only far out on an unbounded side: report the limit
        if math.isinf(bound) and abs(l) >= 0.3 * abs(far) and (l > 0) == (side == "+inf"):
            Phi = _transfers(S, _limit_phi(S, side))
            acts = _actions_at(S, Phi)
            res.limit = side
            res.limit_payments = [acts[a].share * vj for vj in _limit_phi(S, side)] \
                if acts[a].feasible else res.payments
    return res


# ---------------------------------------------------------------------------------------------
# Exact LPs: OPT (any limited-liability contract) and MON (contracts monotone in the reward)
# ---------------------------------------------------------------------------------------------

def _pivot(T, r, col):
    pr = T[r][col]
    T[r] = [v / pr for v in T[r]]
    for i in range(len(T)):
        if i != r and T[i][col] != 0:
            f = T[i][col]
            T[i] = [vi - f * vr for vi, vr in zip(T[i], T[r])]


def _simplex(T, basis, obj, allowed):
    """Minimize obj . z over the tableau T (canonical in `basis`), Bland's rule. Exact."""
    ncol = len(T[0]) - 1
    while True:
        inb = set(basis)
        cb = [obj[b] for b in basis]
        enter = None
        for j in range(ncol):
            if allowed[j] and j not in inb:
                if obj[j] - sum(cb[i] * T[i][j] for i in range(len(T))) < 0:
                    enter = j
                    break
        if enter is None:
            return "optimal"
        leave = None
        for i in range(len(T)):
            if T[i][enter] > 0:
                ratio = T[i][-1] / T[i][enter]
                if leave is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    leave, best = i, ratio
        if leave is None:
            return "unbounded"
        _pivot(T, leave, enter)
        basis[leave] = enter


def lp_min(cost, A, b):
    """Exact two-phase simplex: min cost . z s.t. A z <= b, z >= 0. Returns (value, z) or None."""
    m, nv = len(A), len(cost)
    arts = [i for i in range(m) if b[i] < 0]
    total = nv + m + len(arts)
    T, basis, is_art = [], [], [False] * total
    k = nv + m
    for i in range(m):
        s = -1 if b[i] < 0 else 1
        row = [Fraction(0)] * (total + 1)
        for j in range(nv):
            row[j] = s * A[i][j]
        row[nv + i] = Fraction(s)
        row[-1] = s * b[i]
        if b[i] < 0:
            row[k] = Fraction(1)
            is_art[k] = True
            basis.append(k)
            k += 1
        else:
            basis.append(nv + i)
        T.append(row)
    if arts:
        obj1 = [Fraction(1) if is_art[j] else Fraction(0) for j in range(total)]
        _simplex(T, basis, obj1, [True] * total)
        if sum(obj1[bc] * T[i][-1] for i, bc in enumerate(basis)) != 0:
            return None
        r = 0
        while r < len(T):
            if is_art[basis[r]]:
                piv = next((j for j in range(total) if not is_art[j] and T[r][j] != 0), None)
                if piv is None:
                    del T[r], basis[r]
                    continue
                _pivot(T, r, piv)
                basis[r] = piv
            r += 1
    obj2 = [cost[j] if j < nv else Fraction(0) for j in range(total)]
    if _simplex(T, basis, obj2, [not v for v in is_art]) == "unbounded":
        raise ArithmeticError("unbounded LP")
    z = [Fraction(0)] * nv
    for i, bc in enumerate(basis):
        if bc < nv:
            z[bc] = T[i][-1]
    return sum(cj * zj for cj, zj in zip(cost, z)), z


def min_payment(S: Setting, a: int, monotone: bool = False):
    """Least expected payment of a limited-liability contract (monotone in the reward if asked)
    making action a a participating best response; None if impossible. Exact."""
    A, b = [], []
    for bb in range(S.n):
        if bb != a:
            A.append([S.F[bb][j] - S.F[a][j] for j in range(S.m)])
            b.append(S.c[bb] - S.c[a])
    A.append([-p for p in S.F[a]])
    b.append(-S.c[a])
    if monotone:
        for j in range(S.m):
            for jj in range(S.m):
                if j != jj and S.x[j] <= S.x[jj]:
                    A.append([Fraction(1 if t == j else -1 if t == jj else 0) for t in range(S.m)])
                    b.append(Fraction(0))
    return lp_min(S.F[a], A, b)


def OPT(S: Setting, monotone: bool = False) -> Fraction:
    """OPT (or MON with monotone=True), exactly: max_a R_a - (least payment implementing a)."""
    vals = [S.R[a] - r[0] for a in range(S.n) if (r := min_payment(S, a, monotone)) is not None]
    return max(vals + [Fraction(0)]) if not vals else max(vals)


def MON(S: Setting) -> Fraction:
    return OPT(S, monotone=True)


def is_mlrp(S: Setting) -> bool:
    """MLRP: for actions with c_a < c_b and outcomes with x_j < x_j', F_b,j' F_a,j >= F_b,j F_a,j'."""
    for a in range(S.n):
        for b in range(S.n):
            if S.c[a] < S.c[b]:
                for j in range(S.m):
                    for jj in range(S.m):
                        if S.x[j] < S.x[jj] and S.F[b][jj] * S.F[a][j] < S.F[b][j] * S.F[a][jj]:
                            return False
    return True


@dataclass
class Report:
    setting: Setting
    best: CurvedContract
    concave: CurvedContract
    convex: CurvedContract
    linear: CurvedContract
    mon: Fraction
    opt: Fraction
    mlrp: bool

    def __str__(self) -> str:
        S = self.setting
        f = lambda v: f"{float(v):.10g}"
        s = [f"== {S.name or 'setting'}: {S.n} actions, {S.m} outcomes, MLRP: {self.mlrp}",
             f"LIN (lam = 0)          {f(self.linear.value)}",
             f"CUR, concave lam <= 0  {f(self.concave.value)}",
             f"CUR, convex  lam >= 0  {f(self.convex.value)}",
             f"CUR, all lam           {f(self.best.value)}",
             f"MON                    {f(self.mon)}   (exact: {self.mon})",
             f"OPT                    {f(self.opt)}   (exact: {self.opt})"]
        if self.mlrp and S.n >= 2 and self.best.value > 0:
            s.append(f"MLRP guarantee OPT <= (n-1) CUR: {f(self.opt)} <= {f((S.n - 1) * self.best.value)}")
        s += ["-- best curved contract:", str(self.best),
              "-- best concave contract (diminishing returns):", str(self.concave)]
        return "\n".join(s)


def analyze(S: Setting) -> Report:
    return Report(S, optimize(S), optimize(S, lam_max=0.0), optimize(S, lam_min=0.0),
                  optimize(S, 0.0, 0.0), MON(S), OPT(S), is_mlrp(S))


# ---------------------------------------------------------------------------------------------
# Examples whose values are proved in Lean (CurvedContracts/Results/*)
# ---------------------------------------------------------------------------------------------

EXAMPLES = {
    # main.tex Example 35 (ExConvex): CUR = 13/8 at lam = log 4; LIN = 7/5; OPT = 17/10.
    "ex35": Setting([[1, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 2, 3], [0, "3/10", "3/2"],
                    "main.tex Example 35 (convex optimum)"),
    # main.tex Example 36 (ExConcave): LIN = 1, CUR = MON = 4/3 (as lam -> -inf), OPT = 3/2.
    "ex36": Setting([["3/4", 0, "1/4"], [0, 1, 0]], [0, 2, 4], [0, "1/2"],
                    "main.tex Example 36 (concave limit)"),
    # main.tex Example 37 (ExNonmono): raising alpha can lower the expected reward.
    "ex37": Setting([[1, 0, 0], [0, 1, 0], ["3/5", 0, "2/5"]], [0, 2, 4], [0, "1/5", "1/2"],
                    "main.tex Example 37"),
    # DRT Example 2 (PortExample2): CUR = OPT = 5/3, approached as lam -> +inf, never attained.
    "drt2": Setting([[1, 0], [0, 1]], [1, 3], [0, "4/3"], "DRT Example 2"),
    # Cor 6 port, n = 3 (PortCorollary6.lotModel): CUR = 1, OPT >= 3/2.
    "lottery": Setting([[1, 0, 0], [0, 1, 0], [0, "15/16", "1/16"]], [1, 3, 11], [0, "3/2", "5/2"],
                       "Cor 6 lottery witness"),
    # main.tex Cor 28 witness (CorTwo): CUR = OPT = 3/4, attained at alpha = 0.
    "cor28": Setting([["1/2", "1/4", "1/4"], ["1/4", "1/4", "1/2"]], [0, 1, 2], [0, "1/4"],
                     "Cor 28 tie witness"),
}


def _main(argv=None):
    import argparse
    import json
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--example", choices=sorted(EXAMPLES), help="a built-in example")
    p.add_argument("--json", help='file with {"F": [[...]], "x": [...], "c": [...]}')
    p.add_argument("--lam-min", type=float, default=-INF)
    p.add_argument("--lam-max", type=float, default=INF)
    args = p.parse_args(argv)
    if args.json:
        with open(args.json) as fh:
            d = json.load(fh)
        S = Setting(d["F"], d["x"], d["c"], d.get("name", args.json))
    elif args.example:
        S = EXAMPLES[args.example]
    else:
        for S in EXAMPLES.values():
            print(analyze(S), end="\n\n")
        return
    if args.lam_min == -INF and args.lam_max == INF:
        print(analyze(S))
    else:
        print(optimize(S, args.lam_min, args.lam_max))


if __name__ == "__main__":
    _main()
