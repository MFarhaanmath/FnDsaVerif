"""Append one attempt record to logs/pipeline_attempts.jsonl (schema v2).

Every attempt is logged, including retries and failures. Example:
  python -I scripts/log_attempt.py --task B1 --lemma bigint_add_spec --role prover \
      --model claude-opus-5-5 --tokens 1234 --wall 12.5 --success false \
      --reason tactic-failure --note "omega failed on carry case"
  python -I scripts/log_attempt.py --stats      # summary of the log
"""
import argparse, collections, datetime, json, sys
from pathlib import Path

LOG = Path(__file__).resolve().parent.parent / "logs" / "pipeline_attempts.jsonl"
ROLES = ["spec-writer", "human-gate", "planner", "librarian", "prover",
         "counterexample-finder", "auditor", "ci", "infra"]
REASONS = ["missing-lemma", "bad-plan", "tactic-failure", "false-statement",
           "timeout", "build-error", "audit-violation", "toolchain", "other"]


def parse(argv):
    p = argparse.ArgumentParser()
    p.add_argument("--task", required=True)
    p.add_argument("--lemma", required=True)
    p.add_argument("--role", required=True, choices=ROLES)
    p.add_argument("--model", required=True, help="model id, or 'human' / 'none'")
    p.add_argument("--tokens", type=int, default=None, help="null if not measured")
    p.add_argument("--wall", type=float, default=None, help="wall-clock seconds; null if not measured")
    p.add_argument("--success", required=True, choices=["true", "false"])
    p.add_argument("--reason", choices=REASONS, default=None)
    p.add_argument("--attempt", type=int, default=1)
    p.add_argument("--reused", default="", help="comma-separated reused lemma names")
    p.add_argument("--note", default="")
    a = p.parse_args(argv)
    if a.success == "false" and a.reason is None:
        p.error("--reason is required when --success false")
    if a.success == "true" and a.reason is not None:
        p.error("--reason only applies to failures")
    return a


def stats():
    rows = [json.loads(l) for l in LOG.read_text(encoding="utf-8").splitlines() if l.strip()]
    ok = sum(r["success"] for r in rows)
    print(f"{len(rows)} attempts, {ok} success, {len(rows) - ok} failure")
    print("by role:", dict(collections.Counter(r["role"] for r in rows)))
    print("failure reasons:", dict(collections.Counter(r["reason"] for r in rows if not r["success"])))
    w = [r["wall_s"] for r in rows if r["wall_s"] is not None]
    print(f"wall seconds: {round(sum(w), 1)} over {len(w)} measured attempts")
    t = [r["tokens"] for r in rows if r["tokens"] is not None]
    print(f"tokens: {sum(t)} over {len(t)} measured attempts ({len(rows) - len(t)} unmeasured)")


def main(argv):
    if argv == ["--stats"]:
        stats(); return 0
    a = parse(argv)
    rec = {"schema": 2, "time": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
           "task": a.task, "lemma": a.lemma, "role": a.role, "model": a.model,
           "tokens": a.tokens, "wall_s": a.wall, "attempt": a.attempt,
           "success": a.success == "true", "reason": a.reason,
           "reused": [x for x in a.reused.split(",") if x], "note": a.note}
    LOG.parent.mkdir(exist_ok=True)
    with LOG.open("a", encoding="utf-8") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return 0


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.exit(main(sys.argv[1:]))
