#!/usr/bin/env python3
"""Check that Definition.lean + Results/ state exactly what Showcase.lean states.

Stage B (`--lib LinearContractTheory`):
1. Every `def`/`structure` block of Showcase.lean appears verbatim in Definition.lean.
2. Every theorem of Showcase.lean, and every definition, elaborates identically (`pp.all`) in the
   Showcase environment and in the environment of the library root (Definition + Results).

Stage C (`--lib CurvedContracts`), where Showcase.lean states each claim as `def X : Prop` with a
verdict `theorem X_verdict`:
a. Definition.lean has the Showcase's imports, and its body (from `@[expose] public section` on) is
   the Showcase's definition part verbatim; so every definition is verbatim, in the same order and
   namespaces, and the two definition sets are equal. Each definition also elaborates identically
   (`pp.all`) in the Showcase environment and in the root environment.
b. Every claim `def` of Showcase.lean appears in exactly one file of Results/, no file of Results/
   has a claim that Showcase.lean lacks, the root imports every file of Results/, and every claim
   `def` elaborates identically (`pp.all`) in the two environments.
c. In the root environment, the type of every verdict `X_verdict` is the claim `X` itself or its
   negation `¬ X` (a refuted claim keeps its `def`; only its verdict changes).

Run from anywhere: `python3 scripts/check_showcase_sync.py [--lib LinearContractTheory|CurvedContracts]`
(default: both libraries). Needs a built project (`lake build`).
"""
import argparse, glob, os, re, subprocess, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def read(rel):
    return open(os.path.join(root, rel)).read()


def run_lean(source):
    """Elaborate `source` (a non-module file) with `lake env lean`; return its output."""
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(source)
    try:
        r = subprocess.run(["lake", "env", "lean", f.name], cwd=root, capture_output=True,
                           text=True)
    finally:
        os.unlink(f.name)
    return (r.stdout + r.stderr).replace(f.name, "<file>"), r.returncode


# ---------------------------------------------------------------------------------------------
# Stage B
# ---------------------------------------------------------------------------------------------

def check_stage_b():
    show = read("LinearContractTheory/Showcase.lean")
    defn = read("LinearContractTheory/Definition.lean")

    lines = show[show.index("@[expose] public section"):].split("\n")
    blocks = []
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
            decl = next(l for l in text
                        if re.match(r"^(noncomputable )?(def|theorem|structure) ", l))
            kind, name = re.match(r"^(?:noncomputable )?(def|theorem|structure) (\S+)",
                                  decl).groups()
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
        f"#check @{full(n)}\n" if k == "theorem" else f"#print {full(n)}\n"
        for k, n, _ in blocks)
    outs = [run_lean(f"import {imp}\n" + cmds)[0]
            for imp in ["LinearContractTheory.Showcase", "LinearContractTheory"]]
    if "error" in outs[0] or "error" in outs[1]:
        print("errors while elaborating:\n", outs[0][:2000], outs[1][:2000]); ok = False
    elif outs[0] != outs[1]:
        print("ELABORATED STATEMENTS DIFFER"); ok = False
    n_thm = sum(k == "theorem" for k, _, _ in blocks)
    print(f"[LinearContractTheory] {n_thm} theorems, {len(blocks) - n_thm} definitions: "
          f"{'OK' if ok else 'MISMATCH'}")
    return ok


# ---------------------------------------------------------------------------------------------
# Stage C
# ---------------------------------------------------------------------------------------------

DECL = re.compile(r"^(?:@\[[^\]]*\] )?(?:noncomputable |private |protected )*"
                  r"(def|theorem|lemma|abbrev|structure|instance|inductive|class) (\S+)")


def strip_comments(text):
    """Replace comments (line, block, doc) by spaces, keeping line structure."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i)); i = j
        elif text.startswith("/-", i):
            depth += 1; out.append("  "); i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1; out.append("  "); i += 2
        elif depth > 0:
            out.append("\n" if text[i] == "\n" else " "); i += 1
        else:
            out.append(text[i]); i += 1
    return "".join(out)


def decls_with_namespaces(text):
    """Top-level declarations of `text` (comments stripped) as (kind, full name, line index)."""
    res, scopes = [], []  # scopes: list of (kind, name), kind in {"namespace", "section"}
    for k, l in enumerate(strip_comments(text).split("\n")):
        m = re.match(r"^namespace (\S+)", l)
        if m:
            scopes.append(("namespace", m.group(1))); continue
        m = re.match(r"^(?:noncomputable )?section\b ?(\S*)", l)
        if m and not l.startswith("@["):
            scopes.append(("section", m.group(1))); continue
        m = re.match(r"^end\b ?(\S*)", l)
        if m:
            if scopes:
                scopes.pop()
            continue
        m = DECL.match(l)
        if m:
            ns = ".".join(n for kd, n in scopes if kd == "namespace")
            res.append((m.group(1), f"{ns}.{m.group(2)}" if ns else m.group(2), k))
    return res


def claim_names(text):
    """Names (short) of the claims of `text`: `def X : Prop` with a verdict `theorem X_verdict`."""
    s = strip_comments(text)
    defs = re.findall(r"^def (\S+) : Prop :=", s, re.M)
    verdicts = set(re.findall(r"^theorem (\S+)_verdict\b", s, re.M))
    return [d for d in defs if d in verdicts], defs, verdicts


def check_stage_c():
    ok = True
    show = read("CurvedContracts/Showcase.lean")
    defn = read("CurvedContracts/Definition.lean")
    rootf = read("CurvedContracts.lean")

    def imports(t):
        return re.findall(r"^(?:public )?import (\S+)", t, re.M)

    # (a) definitions: imports and the definition part, verbatim.
    if imports(show) != imports(defn):
        print("Definition.lean: imports differ from Showcase.lean"); ok = False
    S = show.split("\n")
    start = S.index("@[expose] public section")
    claim_start = next(k for k, l in enumerate(S) if re.match(r"^def \S+ : Prop :=", l))
    # back up to the `namespace` line that opens the claim part
    ns_line = max(k for k in range(claim_start) if S[k].startswith("namespace "))
    show_defs = "\n".join(S[start:ns_line]).rstrip()
    D = defn.split("\n")
    defn_defs = "\n".join(D[D.index("@[expose] public section"):]).rstrip()
    if show_defs != defn_defs:
        ok = False
        a, b = show_defs.split("\n"), defn_defs.split("\n")
        k = next((k for k in range(min(len(a), len(b))) if a[k] != b[k]), min(len(a), len(b)))
        print("Definition.lean: definition part is not verbatim from Showcase.lean; first "
              f"difference at Showcase line {start + k + 1}:\n  Showcase:   "
              f"{a[k] if k < len(a) else '<end>'}\n  Definition: {b[k] if k < len(b) else '<end>'}")
    def_decls = [(kd, n) for kd, n, _ in decls_with_namespaces("\n".join(S[:ns_line]))]
    dn_decls = [(kd, n) for kd, n, _ in decls_with_namespaces(defn)]
    if def_decls != dn_decls:
        ok = False
        print("Definition.lean: declaration lists differ:\n  only in Showcase: "
              f"{sorted(set(def_decls) - set(dn_decls))}\n  only in Definition: "
              f"{sorted(set(dn_decls) - set(def_decls))}")
    if claim_names(defn)[0]:
        print(f"Definition.lean: contains claims {claim_names(defn)[0]}"); ok = False

    # (b) claims: the sets agree, each claim in exactly one Results file.
    show_claims, show_defs_prop, _ = claim_names(show)
    if len(show_claims) != len(set(show_claims)):
        print("Showcase.lean: duplicate claims"); ok = False
    files = sorted(glob.glob(os.path.join(root, "CurvedContracts/Results/*.lean")))
    where = {}
    for f in files:
        rel = os.path.relpath(f, root)
        cl, defs_prop, verdicts = claim_names(open(f).read())
        for v in verdicts - set(defs_prop):
            print(f"{rel}: verdict `{v}_verdict` without its claim `def`"); ok = False
        for c in cl:
            where.setdefault(c, []).append(rel)
    for c in show_claims:
        if c not in where:
            print(f"claim `{c}` is in no file of Results/"); ok = False
        elif len(where[c]) > 1:
            print(f"claim `{c}` is in several files: {where[c]}"); ok = False
    for c in where:
        if c not in show_claims:
            print(f"claim `{c}` ({where[c][0]}) is not a claim of Showcase.lean"); ok = False
    root_imports = set(imports(rootf))
    for f in files:
        mod = os.path.relpath(f, root)[:-len(".lean")].replace("/", ".")
        if mod not in root_imports:
            print(f"CurvedContracts.lean does not import {mod}"); ok = False
    for mod in ["CurvedContracts.Definition", "CurvedContracts.DefinitionTests"]:
        if mod not in root_imports:
            print(f"CurvedContracts.lean does not import {mod}"); ok = False
    if "CurvedContracts.Showcase" in root_imports:
        print("CurvedContracts.lean must not import CurvedContracts.Showcase"); ok = False

    # (a), (b): elaborated definitions and claims agree; (c): verdict types.
    def_full = [n for kd, n in def_decls if kd != "theorem"]
    claim_full = [f"CurvedContracts.{c}" for c in show_claims]
    prints = "set_option pp.all true\n" + "".join(
        f'#print "@@@ {n}"\n#print {n}\n' for n in def_full + claim_full)
    out_show, rc_show = run_lean("import CurvedContracts.Showcase\n" + prints)
    verdict_check = """#print "@@@ __verdicts__"
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  for c in CLAIMS do
    let v := Name.mkStr c.getPrefix (c.getString! ++ "_verdict")
    match env.find? v with
    | none => IO.println s!"VERDICT MISSING: {v}"
    | some ci =>
      let t := ci.type.consumeMData
      let isX (e : Expr) := e.consumeMData.isConstOf c
      if isX t || (t.isAppOfArity ``Not 1 && isX t.appArg!) then
        n := n + 1
      else
        IO.println s!"VERDICT TYPE NOT `X` OR `¬ X`: {v} : {t}"
  IO.println s!"verdicts checked: {n}"
""".replace("CLAIMS", "#[" + ", ".join(f"`{n}" for n in claim_full) + "]")
    out_root, rc_root = run_lean("import CurvedContracts\n" + prints + verdict_check)
    if rc_show or rc_root or "error" in out_show or "error" in out_root:
        print("errors while elaborating:\n", out_show[:2000], out_root[:2000]); ok = False
    else:
        def split(out):
            parts = re.split(r"^@@@ (\S+)\n", out, flags=re.M)
            return parts[0], dict(zip(parts[1::2], parts[2::2]))

        # Auxiliary proofs (e.g. the `isLt` proofs of `Fin` literals) are abstracted into
        # constants `<decl>._proof_<k>`, which Lean shares within a module: the Showcase may reuse
        # `IsDisconnectedExample._proof_3` where a Results file creates `prop_small_m_a._proof_1`.
        # Both prove the proposition that their (otherwise identical) context requires, so by
        # proof irrelevance they are interchangeable; their names are normalized away. Their
        # names have different lengths, which moves the pretty printer's line breaks, so
        # whitespace is normalized too (a line break of the printer is a space).
        def norm(s):
            s = re.sub(r"[^\s()\[\]{}@]+\._proof_\d+", "‹aux proof›", s)
            return re.sub(r"\s+", " ", s).strip()
        _, ps = split(out_show)
        _, pr = split(out_root)
        for n in def_full + claim_full:
            a, b = ps.get(n), pr.get(n)
            if a is None or b is None or norm(a) != norm(b):
                ok = False
                print(f"ELABORATED STATEMENT DIFFERS: {n}")
                if a is not None and b is not None:
                    na, nb = norm(a), norm(b)
                    k = next((k for k in range(min(len(na), len(nb))) if na[k] != nb[k]), 0)
                    print(f"  Showcase: …{na[max(0, k - 60):k + 90]}\n"
                          f"  Results:  …{nb[max(0, k - 60):k + 90]}")
        report = pr.get("__verdicts__", "").strip().split("\n")
        if report != [f"verdicts checked: {len(claim_full)}"]:
            ok = False
            print("\n".join(report))
    print(f"[CurvedContracts] {len(def_full)} definitions, {len(show_claims)} claims in "
          f"{len(files)} Results files, {len(show_claims)} verdicts: "
          f"{'OK' if ok else 'MISMATCH'}")
    return ok


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("--lib", choices=["LinearContractTheory", "CurvedContracts", "all"],
                   default="all")
    args = p.parse_args()
    ok = True
    if args.lib in ("LinearContractTheory", "all"):
        ok &= check_stage_b()
    if args.lib in ("CurvedContracts", "all"):
        ok &= check_stage_c()
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
