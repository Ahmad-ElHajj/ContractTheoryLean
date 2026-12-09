# curvedopt: computing the best curved contract

`curvedopt.py` computes the best curved contract `t_j = α·φ_λ(x_j)`, where `φ_λ(y) = (e^{λy} − 1)/λ`, for a hidden-action setting. You can restrict the curvature to any range: for example `λ ≤ 0` for concave contracts with diminishing returns, or `λ ≥ 0` for convex ones. The share `α ≥ 0` is never capped. The script also computes LIN, MON and OPT exactly, by rational linear programming. It uses only the Python standard library.

```sh
python3 curvedopt.py                                    # all built-in examples
python3 curvedopt.py --example ex36 --lam-max 0         # best concave contract
python3 curvedopt.py --json example_setting.json --lam-max 0
python3 test_curvedopt.py                               # tests (about 8 s)
```

```python
from curvedopt import Setting, optimize, analyze
S = Setting(F=[["3/4", 0, "1/4"], [0, 1, 0]], x=[0, 2, 4], c=[0, "1/2"])
print(optimize(S, lam_max=0))   # best contract with diminishing returns
print(analyze(S))               # LIN, concave/convex/all-λ CUR, MON, OPT
```

The inputs are:
- `F[a][j]`: the probability of outcome `j` under action `a`;
- `x[j] ≥ 0`: the principal's reward for outcome `j`;
- `c[a] ≥ 0`: the agent's cost of action `a`.

The agent may refuse a contract, which gives both sides 0. Ties between best responses go to the principal, as in DRT.

## How the algorithm works, and why it is correct

Each step relies on a theorem proved in Lean (library `CurvedContracts`; see `../CURVED_FINDINGS.md`). The Python code itself is not verified.

| Step | Proved fact |
|---|---|
| For a fixed λ, the value is `max_a R_a − α_a(λ)Φ_a(λ)`, where `α_a(λ) = max over rivals b with Φ_b < Φ_a of (c_a − c_b)/(Φ_a − Φ_b)`. This costs O(n²). | `eq_payment_value`, `minCurvedShare_eq_sup_of_strictMono` |
| Do not cap `α ≤ 1`. | `port_linearShare_le_one_wlog` is false |
| Rescaling every Φ by the same constant leaves the value unchanged, so any λ can be evaluated without overflow. | none needed: α absorbs the constant |
| The set of λ where action `a` is implementable is a union of at most (m−2)·C(n,2)+1 closed intervals. The code finds every interval endpoint by bisection, maximizes inside each interval, and searches for intervals thinner than the grid. | `thm_finite` (Descartes' rule for exponential sums) |
| A maximizer exists on every bounded range of λ. The supremum may be reached only as λ → ±∞. Those limits are reported: a bonus on the top reward (λ → +∞) or a flat bonus on every positive reward (λ → −∞). | `prop_usc`, `prop_usc_not_attained`, `prop_extreme_*`, `cor_candidates` |
| Quality: LIN ≤ CUR ≤ MON ≤ OPT. Under MLRP and A1–A3, OPT ≤ (n − 1)·CUR. | `ALG_le_CUR_le_MON_le_OPT`, `mlrp_gap_upper` |

The tests check the following:
- **Values proved in Lean.** Example 35 gives CUR = 13/8 at λ = log 4. Example 36 gives CUR = MON = 4/3 as λ → −∞. DRT Example 2 gives CUR = OPT = 5/3, never attained. The Cor 6 lottery witness gives CUR = 1. The Cor 28 tie witness gives CUR = OPT = 3/4.
- **Random settings.** The value chain holds, the returned contract earns the reported value, and brute force over (α, λ) never does better.
- **Random MLRP settings.** The bound `OPT ≤ (n − 1)·CUR` holds.

In an extra stress run of 300 settings with up to 6 actions and 6 outcomes, a 4× finer grid improved the value by at most 3·10⁻¹⁴.

## Concave contracts (λ ≤ 0): what to expect

- **Shape.** `φ_λ` is concave and capped: `t_j < α/|λ|` (`prop_phi_e`). As λ → −∞ (with α growing), the contract becomes a flat bonus paid on every positive reward (`prop_limits`).
- **Under MLRP, concavity never makes a linearly implementable action cheaper.** Each action's value is non-decreasing in λ (`thm_mlrp`). So under MLRP, the best concave contract for an action that linear contracts can implement is the linear one (λ = 0). Concavity helps only by making implementable an action that linear contracts cannot implement. Examples 35, DRT 2, the lottery and Cor 28 all have the same concave and linear values.
- **Without MLRP, concave contracts can be the best curved contracts of all.** In Example 36 the safe action pays 2 surely; a gamble pays 4 with probability 1/4. A linear contract earns 1 and no convex contract does better. The concave limit "pay 2/3 whenever the reward is positive" earns 4/3: it stops overpaying on the gamble's rare large outcome. This is the best any reward-monotone contract can do (MON = 4/3).
- **Guarantee.** The `(n − 1)` bound relies on λ → +∞, so it does not cover concave contracts alone. They are still at least as good as linear contracts, since λ = 0 is allowed.
