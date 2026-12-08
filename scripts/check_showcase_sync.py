#!/usr/bin/env python3
"""Check that Definition.lean + Results/ state exactly what Showcase.lean states.

1. Every `def`/`structure` block of Showcase.lean appears verbatim in Definition.lean.
2. Every theorem of Showcase.lean, and every definition, elaborates identically (`pp.all`) in the
   Showcase environment and in the environment of the library root (Definition + Results).

Run from the project root: `python3 scripts/check_showcase_sync.py` (needs a built project).
"""
import re, subprocess, sys, tempfile, os

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
show = open(os.path.join(root, "LinearContractTheory/Showcase.lean")).read()
defn = open(os.path.join(root, "LinearContractTheory/Definition.lean")).read()

lines = show[show.index("@[expose] public section"):].split("\n")
blocks, names_thm, names_def = [], [], []
i = 0
while i < len(lines):
    if lines[i].startswith("/--") or lines[i].startswith("open Classical in") or \
            re.match(r"^(noncomputable )?(def|theorem|structure) ", lines[i]):
        j, text = i, []
        if lines[i].startswith("/--"):
            while True:
                text.append(lines[j]); j += 1
                if lines[j - 1].rstrip().endswith("-/"):
                    break
        while j < len(lines) and lines[j].strip():
            text.append(lines[j]); j += 1
        decl = next(l for l in text if re.match(r"^(noncomputable )?(def|theorem|structure) ", l))
        kind, name = re.match(r"^(?:noncomputable )?(def|theorem|structure) (\S+)", decl).groups()
        blocks.append((kind, name, "\n".join(text)))
        i = j
    else:
        i += 1

ok = True
for kind, name, text in blocks:
    if kind != "theorem" and text not in defn:
        print(f"NOT VERBATIM in Definition.lean: {name}"); ok = False

ambig = {"toModel", "Compatible", "IsAmbiguous", "linearContract", "affineContract",
         "worstCase", "IsOptimalLinear"}
def full(n):
    return f"LinearContractTheory.{'AmbiguousSetting.' if n in ambig else ''}{n}"
cmds = "set_option pp.all true\n" + "".join(
    f"#check @{full(n)}\n" if k == "theorem" else f"#print {full(n)}\n" for k, n, _ in blocks)
outs = []
for imp in ["LinearContractTheory.Showcase", "LinearContractTheory"]:
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(f"import {imp}\n" + cmds)
    r = subprocess.run(["lake", "env", "lean", f.name], cwd=root, capture_output=True, text=True)
    outs.append((r.stdout + r.stderr).replace(f.name, "<file>"))
    os.unlink(f.name)
if "error" in outs[0] or "error" in outs[1]:
    print("errors while elaborating:\n", outs[0][:2000], outs[1][:2000]); ok = False
elif outs[0] != outs[1]:
    print("ELABORATED STATEMENTS DIFFER"); ok = False
n_thm = sum(k == "theorem" for k, _, _ in blocks)
print(f"{n_thm} theorems, {len(blocks) - n_thm} definitions: {'OK' if ok else 'MISMATCH'}")
sys.exit(0 if ok else 1)
