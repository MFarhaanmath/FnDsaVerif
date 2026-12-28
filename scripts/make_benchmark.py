#!/usr/bin/env python3
"""T6: export every proved lemma of the library as a standalone benchmark task.

For each `theorem` in FnDsaVerif/*.lean (in file order) we write
  benchmark/tasks/<id>.lean     = file prefix up to the theorem (earlier lemmas keep their
                                  proofs; later ones are absent) + the statement `:= by sorry`
  benchmark/solutions/<id>.lean = the same prefix + the original proof
and benchmark/index.json with difficulty and Mathlib-area tags.
`--verify` compiles every task (must only warn about `sorry`) and every solution (must be clean).
"""
import json, os, re, subprocess, sys
sys.stdout.reconfigure(encoding="utf-8")

ROOT = os.path.normpath(os.path.join(os.path.dirname(__file__), ".."))
FILES = ["NtruSolve", "Tower", "Solver", "Coeffs", "SolveList"]
OUT = os.path.join(ROOT, "benchmark")

AREAS = [  # (regex on proof+statement, Mathlib area)
    (r"AdjoinRoot", "RingTheory.AdjoinRoot"),
    (r"expand|contract|coeff_|divX|Polynomial|ℤ\[X\]|aeval|eval₂", "Algebra.Polynomial"),
    (r"AlgHom|AlgEquiv|algHom_ext|liftAlgHom", "Algebra.Algebra.Hom"),
    (r"map_sub|map_mul|map_add|map_pow|map_intCast|RingHom|→\+\*", "Algebra.Ring.Hom"),
    (r"List\.|List ℤ|length", "Data.List"),
    (r"Int\.gcd|gcdA|gcdB", "Data.Int.GCD"),
    (r"Option|isSome", "Data.Option"),
    (r"Even|omega|Nat\.", "Data.Nat (arithmetic)"),
    (r"linear_combination|ring\b|push_cast", "Tactic (ring/linear_combination)"),
]

DECL = re.compile(r"^(@\[[^\]]*\] )?(theorem|lemma) (\S+)", re.M)
TOP = re.compile(r"^(/--|/-!|@\[|theorem |lemma |def |noncomputable |abbrev |structure |"
                 r"mutual|end |namespace |section |variable |open |#)", re.M)


def split_decl(text, start):
    """End of the declaration starting at `start`: the next top-level item."""
    m = TOP.search(text, start + 1)
    while m and text[m.start():].startswith("@[") is False and m.start() == start:
        m = TOP.search(text, m.end())
    return m.start() if m else len(text)


def statement_of(decl):
    """Statement part of a theorem: before ` :=` or before the first `  |` match arm."""
    arm = re.search(r"\n  \| ", decl)
    eq = decl.find(":=")
    if arm and (eq == -1 or arm.start() < eq):
        return decl[:arm.start()].rstrip()
    return decl[:eq].rstrip()


def difficulty(proof):
    lines = [l for l in proof.strip().splitlines() if l.strip()]
    hard = bool(re.search(r"induction|\n  \| |obtain|split", proof))
    if len(lines) <= 2 and not hard:
        return "easy"
    if len(lines) <= 8 and not re.search(r"induction|\n  \| ", proof):
        return "medium"
    return "hard"


def main(verify):
    os.makedirs(os.path.join(OUT, "tasks"), exist_ok=True)
    os.makedirs(os.path.join(OUT, "solutions"), exist_ok=True)
    index = []
    for mod in FILES:
        text = open(os.path.join(ROOT, "FnDsaVerif", mod + ".lean"), encoding="utf-8").read()
        for m in DECL.finditer(text):
            name = m.group(3)
            start = m.start()
            # include the docstring right above, if any
            doc_start = text.rfind("/--", 0, start)
            if doc_start != -1 and text[doc_start:start].count("-/") == 1 and \
                    text[text.find("-/", doc_start) + 2:start].strip() == "":
                start = doc_start
            end = split_decl(text, m.start())
            decl = text[m.start():end].rstrip()
            stmt = statement_of(decl)
            proof = decl[len(stmt):]
            prefix = text[:start]
            # close namespaces / sections opened in the prefix
            closers = []
            for kind, nm in re.findall(r"^(namespace|section) ?(\S*)", prefix, re.M):
                closers.append(nm)
            for nm in re.findall(r"^end ?(\S*)", prefix, re.M):
                if nm in closers:
                    closers.remove(nm)
            tail = "".join(f"\nend {nm}".rstrip() for nm in reversed(closers)) + "\n"
            doc = text[start:m.start()]
            tid = f"{mod}.{name}"
            task = prefix + doc + stmt + " := by\n  sorry\n" + tail
            sol = prefix + doc + decl + "\n" + tail
            fn = re.sub(r"[^A-Za-z0-9_.]", lambda c: f"u{ord(c.group()):x}", tid)
            open(os.path.join(OUT, "tasks", fn + ".lean"), "w", encoding="utf-8", newline="\n").write(task)
            open(os.path.join(OUT, "solutions", fn + ".lean"), "w", encoding="utf-8", newline="\n").write(sol)
            areas = sorted({a for rx, a in AREAS if re.search(rx, decl)})
            index.append({"id": tid, "file": fn, "module": f"FnDsaVerif.{mod}", "name": name,
                          "difficulty": difficulty(proof), "mathlib_areas": areas,
                          "statement": re.sub(r"\s+", " ", stmt).strip(),
                          "reference_proof_lines": len([l for l in proof.splitlines() if l.strip()])})
    json.dump(index, open(os.path.join(OUT, "index.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print(f"{len(index)} tasks")
    if not verify:
        return 0
    bad = 0
    for t in index:
        for kind in ("tasks", "solutions"):
            path = os.path.join("benchmark", kind, t["file"] + ".lean")
            r = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, capture_output=True,
                               text=True, encoding="utf-8")
            out = r.stdout + r.stderr
            errs = [l for l in out.splitlines() if re.match(r"^\S+:\d+:\d+: error", l)]
            has_sorry = "declaration uses `sorry`" in out or "declaration uses 'sorry'" in out
            ok = not errs and (has_sorry if kind == "tasks" else not has_sorry)
            t[f"{kind}_ok"] = ok
            if not ok:
                bad += 1
                print(f"FAIL {kind} {t['id']}: {errs[:2]} sorry={has_sorry}")
        print(f"{t['id']}: task {'ok' if t['tasks_ok'] else 'FAIL'}, solution {'ok' if t['solutions_ok'] else 'FAIL'}",
              flush=True)
    json.dump(index, open(os.path.join(OUT, "index.json"), "w", encoding="utf-8"), indent=1, ensure_ascii=False)
    print("ALL OK" if bad == 0 else f"{bad} FAILURES")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main("--verify" in sys.argv))
