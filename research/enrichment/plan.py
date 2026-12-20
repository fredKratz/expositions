"""Plan an enrichment run: which proofs, in which batches.

  python3 -I research/enrichment/plan.py --content content --manifest state/manifest.json \
      --upstream-head <sha> --repo-revision <sha> [--batch-size 20] [--max-parallel 20] [--limit 0]
      [--force] [--proof-id ID] --out plan.json

Reads content/proofs and the durable manifest (a missing manifest means nothing is done yet).
Writes plan.json and prints a summary. Deterministic: the same inputs give the same bytes.
"""
import argparse
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enrich_lib import (ENRICHMENT_VERSION, MAX_ATTEMPTS, MAX_BATCHES, REV_RE, canonical,  # noqa: E402
                        declarations_sha, load_json, sha256_file, valid_id)


def inventory(content):
    """Every proof directory: (eligible entries, exclusions {id: reason})."""
    root = os.path.join(content, "proofs")
    eligible, excluded = [], {}
    for name in sorted(os.listdir(root)):
        d = os.path.join(root, name)
        if not os.path.isdir(d):
            continue
        if not valid_id(name):
            excluded[name] = "invalid id"
            continue
        src = load_json(os.path.join(d, "source.json"))
        if not isinstance(src, dict):
            excluded[name] = "no source.json"
            continue
        if src.get("withdrawn"):
            excluded[name] = "withdrawn"
            continue
        files = {f: os.path.join(d, f) for f in ("declarations.json", "original.lean", "statement.lean")}
        missing = [f for f, p in files.items() if not os.path.isfile(p)]
        if missing:
            excluded[name] = "missing " + ", ".join(missing)
            continue
        decl = load_json(files["declarations.json"])
        if not isinstance(decl, dict) or not isinstance(decl.get("nodes"), list):
            excluded[name] = "unreadable declarations.json"
            continue
        nodes = decl["nodes"]
        eligible.append({
            "id": name,
            "proofSha": sha256_file(files["original.lean"]),
            "statementSha": sha256_file(files["statement.lean"]),
            "declarationsSha": declarations_sha(files["declarations.json"]),
            "proofPath": src.get("proofPath"),
            "statementPath": src.get("statementPath"),
            "bytes": os.path.getsize(files["original.lean"]),
            "declarations": len(nodes),
            "edges": sum(len(n.get("deps", [])) for n in nodes),
            "premises": len(decl.get("premises", [])),
        })
    return eligible, excluded


def estimate(p, timings):
    """Expected seconds for one proof: measured time if a previous attempt recorded one, else a size model.
    The model's coefficients are a starting guess; recalibrate them from the benchmark's report."""
    t = timings.get(p["id"])
    if isinstance(t, (int, float)) and t > 0:
        return float(t)
    return round(60 + p["bytes"] / 400 + 0.5 * p["declarations"] + 0.05 * p["edges"] + 0.02 * p["premises"], 1)


def up_to_date(p, rec, snapshot):
    return (isinstance(rec, dict) and rec.get("enrichmentVersion") == ENRICHMENT_VERSION
            and rec.get("proofSha") == p["proofSha"] and rec.get("statementSha") == p["statementSha"]
            and rec.get("declarationsSha") == p["declarationsSha"] and rec.get("upstreamRevision") == snapshot)


def representative(items, n):
    """n proofs spread across the cost range, always including the smallest proof with one declaration and
    the most expensive proof (shared dependencies are then present in every multi-node proof picked)."""
    by_cost = sorted(items, key=lambda p: (p["weight"], p["id"]))
    if n >= len(by_cost):
        return by_cost
    picks = []
    single = [p for p in by_cost if p["declarations"] == 1]
    if single:
        picks.append(single[0])
    for i in range(n):
        q = by_cost[round(i * (len(by_cost) - 1) / max(n - 1, 1))]
        if q not in picks:
            picks.append(q)
    for q in by_cost:  # fill up if quantiles collided
        if len(picks) >= n:
            break
        if q not in picks:
            picks.append(q)
    return sorted(picks[:n], key=lambda p: p["id"])


def balance(items, batch_size):
    """Longest-processing-time first: a proof expected to cost at least an average batch gets a batch of its
    own; the rest go, most expensive first (ties by id), to the open batch with the least load."""
    if not items:
        return []
    target = sum(p["weight"] for p in items) / math.ceil(len(items) / batch_size)
    alone = [p for p in items if batch_size > 1 and len(items) > 1 and p["weight"] >= target]
    rest = [p for p in items if p not in alone]
    batches = [{"ids": [p["id"]], "weight": p["weight"], "isolated": True} for p in alone]
    regular = [{"ids": [], "weight": 0.0, "isolated": False} for _ in range(math.ceil(len(rest) / batch_size))]
    for p in sorted(rest, key=lambda p: (-p["weight"], p["id"])):
        i = min((i for i, b in enumerate(regular) if len(b["ids"]) < batch_size), key=lambda i: (regular[i]["weight"], i))
        regular[i]["ids"].append(p["id"])
        regular[i]["weight"] = round(regular[i]["weight"] + p["weight"], 1)
    out = [{"ids": sorted(b["ids"]), "weight": round(b["weight"], 1), "isolated": b["isolated"]} for b in batches + regular]
    out.sort(key=lambda b: (-b["weight"], b["ids"][0]))
    for i, b in enumerate(out):
        b["index"] = i
    return out


def make_plan(content, manifest, upstream_head, repo_revision, batch_size=20, max_parallel=20, limit=0,
              force=False, proof_id=""):
    if not (1 <= batch_size <= 200):
        raise ValueError("batch_size must be 1-200")
    if not (1 <= max_parallel <= 20):
        raise ValueError("max_parallel must be 1-20")
    if not (0 <= limit <= 100000):
        raise ValueError("limit must be 0-100000")
    if proof_id and not valid_id(proof_id):
        raise ValueError("proof_id is not a valid proof id")
    if proof_id and limit:
        raise ValueError("give proof_id or limit, not both")
    manifest = manifest if isinstance(manifest, dict) else {}
    snapshot = (manifest.get("snapshot") or {}).get("upstreamRevision") or upstream_head
    if not (isinstance(snapshot, str) and REV_RE.match(snapshot)):
        raise ValueError("no valid upstream snapshot revision")
    if not REV_RE.match(repo_revision or ""):
        raise ValueError("repo_revision must be a commit")
    records = manifest.get("records") or {}
    failures = manifest.get("failures") or {}
    timings = manifest.get("timings") or {}

    eligible, excluded = inventory(content)
    by_id = {p["id"]: p for p in eligible}
    if proof_id and proof_id not in by_id:
        raise ValueError("proof %s is not eligible: %s" % (proof_id, excluded.get(proof_id, "no such proof")))
    todo, done, gave_up = [], [], []
    for p in eligible:
        if proof_id and p["id"] != proof_id:
            continue
        if not force and up_to_date(p, records.get(p["id"]), snapshot):
            done.append(p["id"])
            continue
        f = failures.get(p["id"])
        if not force and not proof_id and isinstance(f, dict) and f.get("attempts", 0) >= MAX_ATTEMPTS \
                and f.get("proofSha") == p["proofSha"]:
            gave_up.append(p["id"])
            continue
        p = dict(p, weight=estimate(p, timings))
        todo.append(p)
    if limit:
        todo = representative(todo, limit)
    wave_cap = MAX_BATCHES * batch_size
    later = max(0, len(todo) - wave_cap)
    if later:  # beyond one run's matrix: the next run plans the rest
        todo = sorted(todo, key=lambda p: p["id"])[:wave_cap]
    batches = balance(todo, batch_size)
    weights = [b["weight"] for b in batches]
    total = sum(weights)
    waves = math.ceil(len(batches) / max_parallel) if batches else 0
    plan = {
        "enrichmentVersion": ENRICHMENT_VERSION,
        "repoRevision": repo_revision,
        "snapshot": {"upstreamRevision": snapshot, "newSnapshot": snapshot != (manifest.get("snapshot") or {}).get("upstreamRevision")},
        "settings": {"batchSize": batch_size, "maxParallel": max_parallel, "limit": limit, "force": force, "proofId": proof_id},
        "counts": {"proofDirectories": len(eligible) + len(excluded), "eligible": len(eligible), "planned": len(todo),
                   "upToDate": len(done), "gaveUp": len(gave_up), "excluded": len(excluded), "deferredToNextRun": later,
                   "batches": len(batches), "isolatedBatches": sum(b["isolated"] for b in batches)},
        "excluded": excluded,
        "gaveUp": sorted(gave_up),
        "capacity": {"estimatedProofSeconds": round(total), "heaviestBatchSeconds": max(weights, default=0),
                     "medianBatchSeconds": sorted(weights)[len(weights) // 2] if weights else 0,
                     "estimatedElapsedSeconds": round(max(total / max_parallel, max(weights, default=0))) if batches else 0,
                     "waves": waves},
        "proofs": {p["id"]: {k: p[k] for k in ("proofSha", "statementSha", "declarationsSha", "proofPath",
                                              "statementPath", "weight")} for p in todo},
        "batches": batches,
    }
    return plan


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--content", required=True)
    ap.add_argument("--manifest", default="")
    ap.add_argument("--upstream-head", default="")
    ap.add_argument("--repo-revision", required=True)
    ap.add_argument("--batch-size", type=int, default=20)
    ap.add_argument("--max-parallel", type=int, default=20)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--force", action="store_true")
    ap.add_argument("--proof-id", default="")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    manifest = load_json(a.manifest) if a.manifest else None
    try:
        plan = make_plan(a.content, manifest, a.upstream_head, a.repo_revision, a.batch_size, a.max_parallel,
                         a.limit, a.force, a.proof_id)
    except ValueError as e:
        print("plan: " + str(e), file=sys.stderr)
        return 2
    with open(a.out, "w", encoding="utf-8") as f:
        f.write(canonical(plan) + "\n")
    c, cap = plan["counts"], plan["capacity"]
    print("snapshot upstream %s (%s)" % (plan["snapshot"]["upstreamRevision"], "new" if plan["snapshot"]["newSnapshot"] else "from manifest"))
    print("proof directories %(proofDirectories)d, eligible %(eligible)d, up to date %(upToDate)d, gave up %(gaveUp)d, "
          "excluded %(excluded)d, planned %(planned)d, deferred to next run %(deferredToNextRun)d" % c)
    print("batches %d (%d isolated), heaviest %ss, median %ss, estimated %ss of proof time, ~%ss elapsed in %d wave(s) of %d"
          % (c["batches"], c["isolatedBatches"], cap["heaviestBatchSeconds"], cap["medianBatchSeconds"],
             cap["estimatedProofSeconds"], cap["estimatedElapsedSeconds"], cap["waves"], plan["settings"]["maxParallel"]))
    for k, v in sorted(plan["excluded"].items()):
        print("excluded %s: %s" % (k, v))
    return 0


if __name__ == "__main__":
    sys.exit(main())
