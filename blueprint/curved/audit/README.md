# Stage C statement audit (December 2026)

Five independent auditors checked `CurvedContracts/Showcase.lean` over three rounds, and all five ended satisfied:

| Auditor | Model | Scope | Final round |
|---|---|---|---|
| A | Opus | definitions; wrote `CurvedContracts/DefinitionTests.lean` | 2 |
| B | Opus | fidelity to main.tex | 3 |
| C | Opus | fidelity of the ports (DRT, Stage B) | 3 |
| D | Opus | independent, holistic; saw no other reports | 3 |
| E | Fable | independent, holistic; saw no other reports | 3 |

## Contents

- `reports/`: every audit report. Classes: E-def / E-stmt / E-junk are encoding errors, fixed during the audit. F is a mathematically false claim, kept as stated and settled later by refutation. S is a suggestion.
- `E_round3_gap_proof.md`: auditor E's paper proof of the new claim `mlrp_gap_upper`, OPT ≤ (n − 1)·CUR under MLRP. Auditors B, C and D checked it in round 3.
- `lean/`: the auditors' scratch Lean files. They contain sorry-free refutations of several claims, and λ = 0 reduction lemmas, for reuse when the verdicts are proved. They are **not** part of the build, and their imports refer to `CurvedContracts.Showcase`.
