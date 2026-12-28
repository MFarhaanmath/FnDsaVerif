"""Mechanical auditor for FnDsaVerif.

Checks (any violation -> exit 1):
  1. frozen statements: sha256 of each frozen declaration's statement text
     (whitespace-normalised, with the file's preceding `variable` context)
     equals the hash recorded in frozen/statements.json;
  2. no `sorry` / `admit` in checked sources, and no "declaration uses 'sorry'"
     in the build log (if one is given with --build-log);
  3. `#print axioms` of every frozen theorem and every name in
     scripts/Axioms.lean is a subset of {propext, Classical.choice, Quot.sound};
  4. no `native_decide`, `axiom`, `implemented_by`, `extern`,
     `debug.skipKernelTC` outside frozen/allow_native_decide.txt.

Usage:
  python -I scripts/audit.py [--build-log FILE] [--skip-axioms]
  python -I scripts/audit.py --freeze NAME ...   (human gate only: records hashes)
  python -I scripts/audit.py --show NAME         (print the extracted text)
"""
import hashlib, json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FROZEN = ROOT / "frozen" / "statements.json"
ALLOW = ROOT / "frozen" / "allow_native_decide.txt"
SCAN_DIRS = ["FnDsaVerif", "FnDsaVerif.lean", "test"]
OK_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
DECL_RE = r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*" \
          r"(theorem|lemma|def|structure|abbrev|instance|class|inductive)\s+{name}(?=[\s:({{\[]|$)"


def strip_comments(src: str) -> str:
    """Remove -- line comments and nested /- -/ block comments (incl. docstrings)."""
    out, i, depth, n = [], 0, 0, len(src)
    while i < n:
        if src.startswith("/-", i):
            depth += 1; i += 2; continue
        if depth and src.startswith("-/", i):
            depth -= 1; i += 2; continue
        if depth:
            if src[i] == "\n": out.append("\n")
            i += 1; continue
        if src.startswith("--", i):
            j = src.find("\n", i); i = n if j < 0 else j; continue
        if src[i] == '"':  # string literal
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1; continue
        out.append(src[i]); i += 1
    return "".join(out)


def extract(entry):
    """Return the statement text of a frozen declaration."""
    src = strip_comments((ROOT / entry["file"]).read_text(encoding="utf-8"))
    short = entry["decl"]
    ms = list(re.finditer(DECL_RE.format(name=re.escape(short)), src, re.M))
    if len(ms) != 1:
        raise LookupError(f"{entry['name']}: found {len(ms)} declarations of '{short}' "
                          f"in {entry['file']}")
    m = ms[0]
    kind = m.group(1)
    rest = src[m.start():]
    if kind in ("theorem", "lemma"):
        depth, end = 0, None
        for i, c in enumerate(rest):
            if c in "([{⟨": depth += 1
            elif c in ")]}⟩": depth -= 1
            elif depth == 0 and rest.startswith(":=", i):
                end = i; break
        if end is None:
            raise LookupError(f"{entry['name']}: no ':=' after statement")
        body = rest[:end]
    else:  # definitions/structures: the whole block, to the next top-level line
        mm = re.search(r"\n(?=\S)", rest)
        body = rest if mm is None else rest[:mm.start()]
    return " ".join((variable_context(src[:m.start()]) + "\n" + body).split())


def variable_context(prefix):
    """The `variable` commands still in scope at the end of `prefix`: a `variable` belongs to
    the innermost open `section`/`namespace` and goes out of scope at its `end`."""
    scopes = [[]]
    cmds = re.finditer(r"^(section|namespace|end|variable)\b.*?(?=\n\S|\Z)", prefix, re.M | re.S)
    for c in cmds:
        kw = c.group(1)
        if kw in ("section", "namespace"):
            scopes.append([])
        elif kw == "end":
            if len(scopes) > 1:
                scopes.pop()
        else:
            scopes[-1].append(c.group(0))
    return "\n".join(v for s in scopes for v in s)


def sha(text): return hashlib.sha256(text.encode("utf-8")).hexdigest()


def load_frozen():
    return json.loads(FROZEN.read_text(encoding="utf-8")) if FROZEN.exists() else {"statements": []}


def check_frozen(errors, warnings):
    data = load_frozen()
    for e in data["statements"]:
        try:
            h = sha(extract(e))
        except (LookupError, OSError) as ex:
            errors.append(f"FROZEN MISSING: {ex}"); continue
        if h != e["sha256"]:
            errors.append(f"FROZEN STATEMENT CHANGED: {e['name']} ({e['file']}) "
                          f"expected {e['sha256'][:12]} got {h[:12]}")
        if not e.get("approved_by"):
            warnings.append(f"not yet human-approved: {e['name']}")
    return data


def lean_files():
    for d in SCAN_DIRS:
        p = ROOT / d
        yield from ([p] if p.is_file() else sorted(p.rglob("*.lean")))


def check_tokens(errors, build_log):
    allow = set()
    if ALLOW.exists():
        allow = {l.strip() for l in ALLOW.read_text().splitlines()
                 if l.strip() and not l.startswith("#")}
    for f in lean_files():
        rel = f.relative_to(ROOT).as_posix()
        code = strip_comments(f.read_text(encoding="utf-8"))
        for ln, line in enumerate(code.splitlines(), 1):
            if re.search(r"\b(sorry|admit)\b", line):
                errors.append(f"SORRY: {rel}:{ln}: {line.strip()}")
            if re.search(r"\bnative_decide\b", line) and f"{rel}:{ln}" not in allow:
                errors.append(f"NATIVE_DECIDE (not allow-listed): {rel}:{ln}")
            if re.search(r"^\s*(private\s+)?axiom\s", line):
                errors.append(f"AXIOM DECLARATION: {rel}:{ln}: {line.strip()}")
            if re.search(r"implemented_by|@\[extern|debug\.skipKernelTC", line):
                errors.append(f"KERNEL BYPASS: {rel}:{ln}: {line.strip()}")
    if build_log:
        log = Path(build_log).read_text(encoding="utf-8", errors="replace")
        for m in re.finditer(r"^.*declaration uses [`']sorry[`'].*$", log, re.M):
            errors.append(f"SORRY (build log): {m.group(0).strip()}")


def check_axioms(errors, data):
    base = (ROOT / "scripts" / "Axioms.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)", base, re.M)
    for e in data["statements"]:
        if e.get("kind", "theorem") == "theorem" and e["name"] not in names:
            names.append(e["name"])
    tmp = ROOT / "scripts" / "_AuditAxioms.lean"
    tmp.write_text("import FnDsaVerif\n" + "".join(f"#print axioms {n}\n" for n in names),
                   encoding="utf-8")
    try:
        r = subprocess.run(["lake", "env", "lean", str(tmp.relative_to(ROOT))], cwd=ROOT,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
    finally:
        tmp.unlink(missing_ok=True)
    out = r.stdout + r.stderr
    seen = set()
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", out):
        seen.add(m.group(1))
        bad = {a.strip() for a in m.group(2).split(",") if a.strip()} - OK_AXIOMS
        if bad:
            errors.append(f"UNEXPECTED AXIOMS: {m.group(1)}: {sorted(bad)}")
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", out):
        seen.add(m.group(1))
    for n in names:
        if n not in seen:
            errors.append(f"AXIOM CHECK: no result for {n}")
    if r.returncode != 0 or re.search(r"\berror\b", out):
        errors.append("AXIOM CHECK: lean reported an error:\n" + out[-2000:])
    return len(names)


def main(argv):
    if argv[:1] == ["--show"]:
        e = next(x for x in load_frozen()["statements"] if x["name"] == argv[1])
        print(extract(e)); return 0
    if argv[:1] in (["--freeze"], ["--freeze-all"]):
        data = load_frozen()
        names = [x["name"] for x in data["statements"]] if argv[0] == "--freeze-all" else argv[1:]
        for name in names:
            e = next(x for x in data["statements"] if x["name"] == name)
            e["sha256"] = sha(extract(e))
            print(f"froze {name} -> {e['sha256'][:12]}")
        FROZEN.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
        return 0
    build_log = argv[argv.index("--build-log") + 1] if "--build-log" in argv else None
    errors, warnings = [], []
    data = check_frozen(errors, warnings)
    check_tokens(errors, build_log)
    n_ax = 0 if "--skip-axioms" in argv else check_axioms(errors, data)
    for w in warnings: print("warning:", w)
    for e in errors: print(e)
    print(f"audit: {len(data['statements'])} frozen statements, {n_ax} axiom checks, "
          f"{len(errors)} violations")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
