#!/usr/bin/env python3
"""Check one or more files of `CurvedContracts/Results/` before landing a change to them.

For each file:
1. Claims are unchanged: the file has the same claims (`def X : Prop` with a verdict
   `theorem X_verdict`) as `git show HEAD:<file>`, and the body of each claim `def` is textually
   identical to HEAD's, ignoring whitespace and comments. If the file is not in HEAD yet, the
   reference is the frozen `HEAD:CurvedContracts/Showcase.lean` (the claims the file states).
2. Verdicts: the type of each verdict `X_verdict` is `X` or `¬ X`, both as written and as
   elaborated.
3. No forbidden token outside comments: `sorry`, `admit`, `native_decide`, `axiom`,
   `implemented_by`, `unsafe` (`sorry` is allowed with `--allow-sorry`).
4. `lake env lean <file>` reports no error, and no `declaration uses 'sorry'` warning (unless
   `--allow-sorry`). The file is elaborated as a temporary copy with the elaborated verdict check
   of 2 appended; messages are reported against the original path.

Prints `OK` or `FAIL` per file; exits with status 1 if any file fails. Needs the file's imports to
be built (`lake build CurvedContracts.Definition`, or whatever else the file imports).

Usage: `python3 scripts/check_curved_file.py [--allow-sorry] CurvedContracts/Results/<File>.lean …`
`--allow-sorry` is for files that are deliberately left unproved (e.g. a verdict still `sorry`).
"""
import argparse, os, re, subprocess, sys, tempfile

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from check_showcase_sync import strip_comments  # noqa: E402

FORBIDDEN = ["sorry", "admit", "native_decide", "axiom", "implemented_by", "unsafe"]
SHOWCASE = "CurvedContracts/Showcase.lean"


def git_show(rel):
    r = subprocess.run(["git", "show", f"HEAD:{rel}"], cwd=root, capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def strip_strings(code):
    return re.sub(r'"(?:[^"\\\n]|\\.)*"', '""', code)


def ws(s):
    return re.sub(r"\s+", " ", s).strip()


def claims(text):
    """{X: (def text, verdict type text)} for the claims of `text` (comments stripped).

    A claim `def` runs from its `def X : Prop :=` line through its indented continuation lines; a
    verdict's type is the text between `theorem X_verdict` and its `:=`."""
    code = strip_comments(text)
    lines = code.split("\n")
    defs, verdicts = {}, {}
    for k, l in enumerate(lines):
        m = re.match(r"^def (\S+) : Prop :=", l)
        if m:
            j = k + 1
            while j < len(lines) and (not lines[j].strip() or lines[j][0] in " \t"):
                j += 1
            defs.setdefault(m.group(1), []).append("\n".join(lines[k:j]))
    for m in re.finditer(r"^theorem (\S+)_verdict\b(.*?):=", code, re.M | re.S):
        verdicts.setdefault(m.group(1), []).append(m.group(2))
    return defs, verdicts


def verdict_type_ok(name, typ):
    """`typ` is ` : X` or ` : ¬ X` (whitespace-insensitive; `CurvedContracts.` prefix allowed)."""
    t = ws(typ)
    m = re.fullmatch(r":\s*(¬\s*)?\(?\s*(?:CurvedContracts\.)?(\S+?)\s*\)?", t)
    return bool(m) and m.group(2) == name


def check_file(path, allow_sorry):
    problems, notes = [], []
    rel = os.path.relpath(os.path.abspath(path), root)
    text = open(path).read()
    head = git_show(rel)
    defs, verdicts = claims(text)

    # 1. claims unchanged
    if head is None:
        notes.append(f"not in HEAD; claims compared with HEAD:{SHOWCASE}")
        ref_defs, _ = claims(git_show(SHOWCASE) or "")
        ref_defs = {n: d for n, d in ref_defs.items() if n in defs}
    else:
        ref_defs, _ = claims(head)
    for n, ds in defs.items():
        if len(ds) > 1:
            problems.append(f"claim `{n}` defined {len(ds)} times")
        if n not in verdicts:
            problems.append(f"claim `{n}` has no verdict `{n}_verdict`")
    for n in verdicts:
        if n not in defs:
            problems.append(f"verdict `{n}_verdict` has no claim `def {n} : Prop`")
    claim_names = [n for n in defs if n in verdicts]
    for n in claim_names:
        if n not in ref_defs:
            problems.append(f"claim `{n}` is not in the reference (HEAD) version")
        elif ws(defs[n][0]) != ws(ref_defs[n][0]):
            problems.append(f"claim `{n}`: `def` differs from the reference (HEAD) version")
    for n in ref_defs:
        if n not in defs:
            problems.append(f"claim `{n}` of the reference (HEAD) version is missing")

    # 2. verdict types, as written
    for n in claim_names:
        for typ in verdicts[n]:
            if not verdict_type_ok(n, typ):
                problems.append(f"verdict `{n}_verdict` has type `{ws(typ)[1:].strip()}`, "
                                f"not `{n}` or `¬ {n}`")

    # 3. forbidden tokens outside comments
    code = strip_strings(strip_comments(text))
    for tok in FORBIDDEN:
        if tok == "sorry" and allow_sorry:
            continue
        for m in re.finditer(rf"(?<![\w.']){tok}(?![\w'])", code):
            line = code.count("\n", 0, m.start()) + 1
            problems.append(f"forbidden token `{tok}` at line {line}")

    # 4. elaboration, with the elaborated verdict check appended
    full = [f"CurvedContracts.{n}" for n in claim_names]
    check = """

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  for c in CLAIMS do
    let v := Name.mkStr c.getPrefix (c.getString! ++ "_verdict")
    match env.find? v with
    | none => IO.println s!"@@@ VERDICT MISSING: {v}"
    | some ci =>
      let t := ci.type.consumeMData
      let isX (e : Expr) := e.consumeMData.isConstOf c
      unless isX t || (t.isAppOfArity ``Not 1 && isX t.appArg!) do
        IO.println s!"@@@ VERDICT TYPE NOT `X` OR `¬ X`: {v} : {t}"
  IO.println "@@@ verdict check done"
""".replace("CLAIMS", "#[" + ", ".join(f"`{n}" for n in full) + "]")
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False) as f:
        f.write(text + check)
    try:
        r = subprocess.run(["lake", "env", "lean", f.name], cwd=root, capture_output=True,
                           text=True)
    finally:
        os.unlink(f.name)
    out = (r.stdout + r.stderr).replace(f.name, rel)
    n_lines = text.count("\n") + 1
    errors = [l for l in out.split("\n") if re.match(rf"^{re.escape(rel)}:\d+:\d+: error", l)]
    sorry_w = [l for l in out.split("\n")
               if re.match(rf"^{re.escape(rel)}:\d+:\d+: warning: declaration uses .sorry.", l)]
    other_w = [l for l in out.split("\n") if re.match(rf"^{re.escape(rel)}:\d+:\d+: warning", l)
               and l not in sorry_w]
    for l in errors:
        line = int(l.split(":")[1])
        problems.append(("error in the appended verdict check: " if line > n_lines else "")
                        + l[len(rel) + 1:])
    if r.returncode and not errors:
        problems.append(f"`lake env lean` failed:\n{out[:2000]}")
    if sorry_w and not allow_sorry:
        problems += [l[len(rel) + 1:] for l in sorry_w]
    elif sorry_w:
        notes.append(f"{len(sorry_w)} `sorry` warning(s) (allowed)")
    if other_w:
        notes.append(f"{len(other_w)} other warning(s): " + "; ".join(l[len(rel) + 1:]
                                                                  for l in other_w[:5]))
    for l in out.split("\n"):
        if l.startswith("@@@ VERDICT"):
            problems.append("elaborated " + l[4:])
    if not errors and "@@@ verdict check done" not in out:
        problems.append("the elaborated verdict check did not run")

    status = "FAIL" if problems else "OK"
    print(f"{status} {rel} ({len(claim_names)} claims)")
    for p in problems:
        print(f"  - {p}")
    for n in notes:
        print(f"  note: {n}")
    return not problems


def main():
    p = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    p.add_argument("files", nargs="+")
    p.add_argument("--allow-sorry", action="store_true",
                   help="allow `sorry` (for files deliberately left unproved)")
    args = p.parse_args()
    ok = True
    for f in args.files:
        ok &= check_file(f, args.allow_sorry)
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
