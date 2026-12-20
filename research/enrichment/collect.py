"""Trusted half of enrich.yml: validate the extraction jobs' artifacts and fold them into the durable manifest.

  python3 -I research/enrichment/collect.py --plan plan.json [--plan-sha SHA] --artifacts artifacts \
      --content content [--manifest state/manifest.json] --run-id ID --out publish

Reads artifacts as data only. Takes from artifacts/enrich-batch-<i>/ only <id>.json, <id>.failed.json for the
ids the plan put in batch i, and report.json; anything else is ignored and reported. Every record is checked
against the snapshot it was planned from (digests recomputed here from content/, not taken from the job).
Writes to --out: shard-<run>-<i>.jsonl.gz per batch with valid records, report-<run>.json, and manifest.json
(upload the manifest last: it is the commit point). Idempotent: collecting the same artifacts again gives the
same shards and manifest.
"""
import argparse
import os
import statistics
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enrich_lib import (ENRICHMENT_VERSION, MAX_LOG, MAX_RECORD_BYTES, canonical, declarations_sha,  # noqa: E402
                        load_json, sha256_bytes, sha256_file, shard_bytes, valid_id, validate_record, write_json)

MAX_REPORT_BYTES = 1 << 20
_NUM_KEYS = ("checkSeconds", "extractSeconds", "totalSeconds", "maxRssKb", "freeDiskBytes", "outputBytes")


def read_json_file(path, limit):
    if os.path.islink(path) or not os.path.isfile(path):
        return None, "not a regular file"
    if os.path.getsize(path) > limit:
        return None, "over the size limit"
    v = load_json(path)
    return (v, None) if v is not None else (None, "not JSON")


def clean_report(raw, ids):
    """Only numeric fields of known proofs survive from a job's report."""
    out = {}
    if not isinstance(raw, dict):
        return {}, None
    for e in raw.get("proofs", []) if isinstance(raw.get("proofs"), list) else []:
        if isinstance(e, dict) and e.get("proofId") in ids:
            out[e["proofId"]] = {k: e[k] for k in _NUM_KEYS if isinstance(e.get(k), (int, float)) and not isinstance(e.get(k), bool)}
    setup = raw.get("setupSeconds")
    return out, setup if isinstance(setup, (int, float)) and not isinstance(setup, bool) else None


def pct(xs, q):
    if not xs:
        return None
    xs = sorted(xs)
    return xs[min(len(xs) - 1, int(round(q * (len(xs) - 1))))]


def collect(plan, artifacts, content, manifest, run_id):
    if not (isinstance(run_id, str) and run_id.isdigit()):
        raise ValueError("run id must be digits")
    manifest = manifest if isinstance(manifest, dict) else {}
    snap = plan["snapshot"]["upstreamRevision"]
    have = (manifest.get("snapshot") or {}).get("upstreamRevision")
    if have and have != snap:
        raise ValueError("plan snapshot %s differs from the manifest's %s" % (snap, have))
    if manifest.get("enrichmentVersion", ENRICHMENT_VERSION) != ENRICHMENT_VERSION:
        raise ValueError("manifest is for another enrichment version")
    records = dict(manifest.get("records") or {})
    failures = dict(manifest.get("failures") or {})
    timings = dict(manifest.get("timings") or {})
    shards = dict(manifest.get("shards") or {})
    outputs, ignored, problems, rejected = {}, [], [], {}
    missing, failed, accepted, reconcile = [], {}, [], {}
    per_proof, setups = {}, []

    for b in plan["batches"]:
        ids = set(b["ids"])
        d = os.path.join(artifacts, "enrich-batch-%d" % b["index"])
        if not os.path.isdir(d) or os.path.islink(d):
            missing.extend(sorted(ids))
            continue
        allowed = {"report.json"} | {i + ".json" for i in ids} | {i + ".failed.json" for i in ids}
        for name in sorted(os.listdir(d)):
            if name not in allowed:
                ignored.append("enrich-batch-%d/%s" % (b["index"], name))
        rep, setup = clean_report(read_json_file(os.path.join(d, "report.json"), MAX_REPORT_BYTES)[0], ids)
        per_proof.update(rep)
        if setup is not None:
            setups.append(setup)
        good = []
        for pid in sorted(ids):
            ok_path, fail_path = os.path.join(d, pid + ".json"), os.path.join(d, pid + ".failed.json")
            has_ok, has_fail = os.path.lexists(ok_path), os.path.lexists(fail_path)
            info = plan["proofs"][pid]
            if has_ok and has_fail:
                rejected[pid] = "both a record and a failure"
                continue
            if has_fail:
                f, err = read_json_file(fail_path, MAX_REPORT_BYTES)
                f = f if isinstance(f, dict) else {}
                phase = f.get("phase") if isinstance(f.get("phase"), str) and len(f.get("phase", "")) <= 20 else "unknown"
                ex = f.get("exit") if isinstance(f.get("exit"), int) else None
                log = f.get("log")[-MAX_LOG:] if isinstance(f.get("log"), str) else (err or "")
                failed[pid] = {"phase": phase, "exit": ex, "log": log}
                continue
            if not has_ok:
                missing.append(pid)
                continue
            rec, err = read_json_file(ok_path, MAX_RECORD_BYTES)
            if err:
                rejected[pid] = err
                continue
            cdir = os.path.join(content, "proofs", pid)
            expect = {
                "proofId": pid, "upstreamRevision": snap,
                "proofSha": sha256_file(os.path.join(cdir, "original.lean")),
                "statementSha": sha256_file(os.path.join(cdir, "statement.lean")),
                "declarationsSha": declarations_sha(os.path.join(cdir, "declarations.json")),
                "declarations": load_json(os.path.join(cdir, "declarations.json"), {}),
            }
            if (expect["proofSha"], expect["statementSha"], expect["declarationsSha"]) != \
                    (info["proofSha"], info["statementSha"], info["declarationsSha"]):
                rejected[pid] = "content changed since the plan; collect from the plan's revision"
                continue
            probs, rc = validate_record(rec, expect)
            if probs:
                rejected[pid] = "; ".join(probs)[:MAX_LOG]
                continue
            good.append(rec)
            if rc:
                reconcile[pid] = rc
        if good:
            name = "shard-%s-%d.jsonl.gz" % (run_id, b["index"])
            data = shard_bytes(good)
            outputs[name] = data
            shards[name] = {"sha256": sha256_bytes(data), "bytes": len(data), "proofIds": [r["proofId"] for r in sorted(good, key=lambda r: r["proofId"])]}
            for r in good:
                pid = r["proofId"]
                prev = records.get(pid)
                line_sha = sha256_bytes(canonical(r).encode("utf-8"))
                if prev and prev.get("sha256") != line_sha and not plan["settings"]["force"]:
                    problems.append("%s: a different record is already in the manifest; kept the new one" % pid)
                records[pid] = {
                    "shard": name, "sha256": line_sha,
                    **{k: r[k] for k in ("enrichmentVersion", "proofSha", "statementSha", "declarationsSha", "upstreamRevision",
                                         "formalConjecturesRevision", "mathlibRevision", "leanVersion", "extractorRevision")},
                    "reconciled": pid not in reconcile,
                }
                if pid in reconcile:
                    records[pid]["reconcile"] = reconcile[pid]
                failures.pop(pid, None)
                accepted.append(pid)

    for pid, why in rejected.items():
        failed[pid] = {"phase": "collect", "exit": None, "log": why}
    for pid, f in failed.items():
        prev = failures.get(pid) if isinstance(failures.get(pid), dict) else {}
        same = prev.get("proofSha") == plan["proofs"][pid]["proofSha"]
        failures[pid] = dict(f, proofId=pid, proofSha=plan["proofs"][pid]["proofSha"], run=run_id,
                             attempts=(prev.get("attempts", 0) if same else 0) + 1)
    for pid, r in per_proof.items():
        if isinstance(r.get("totalSeconds"), (int, float)):
            timings[pid] = r["totalSeconds"]
    # Drop shards no record points to any more (superseded by a forced rerun).
    live = {r["shard"] for r in records.values()}
    shards = {k: v for k, v in shards.items() if k in live}

    new_manifest = {
        "enrichmentVersion": ENRICHMENT_VERSION,
        "snapshot": {"upstreamRevision": snap},
        "records": dict(sorted(records.items())),
        "failures": dict(sorted(failures.items())),
        "timings": dict(sorted(timings.items())),
        "shards": dict(sorted(shards.items())),
    }
    secs = [r["totalSeconds"] for r in per_proof.values() if "totalSeconds" in r]
    ok_secs = [per_proof[p]["totalSeconds"] for p in accepted if "totalSeconds" in per_proof.get(p, {})]
    phases = {}
    for f in failed.values():
        phases[f["phase"]] = phases.get(f["phase"], 0) + 1
    report = {
        "runId": run_id, "repoRevision": plan["repoRevision"], "snapshot": snap, "planned": len(plan["proofs"]),
        "accepted": len(accepted), "failed": len(failed), "missing": len(missing), "notReconciled": sorted(reconcile),
        "failuresByPhase": dict(sorted(phases.items())), "failedIds": sorted(failed), "missingIds": sorted(missing),
        "ignoredFiles": ignored, "problems": problems,
        "proofSeconds": {"median": statistics.median(secs) if secs else None, "p90": pct(secs, 0.9), "max": max(secs, default=None),
                         "medianAccepted": statistics.median(ok_secs) if ok_secs else None},
        "checkSecondsMedian": statistics.median([r["checkSeconds"] for r in per_proof.values() if "checkSeconds" in r] or [0]),
        "extractSecondsMedian": statistics.median([r["extractSeconds"] for r in per_proof.values() if "extractSeconds" in r] or [0]),
        "setupSeconds": {"median": statistics.median(setups) if setups else None, "max": max(setups, default=None), "jobs": len(setups)},
        "maxRssKb": max((r["maxRssKb"] for r in per_proof.values() if "maxRssKb" in r), default=None),
        "minFreeDiskBytes": min((r["freeDiskBytes"] for r in per_proof.values() if "freeDiskBytes" in r), default=None),
        "compressedBytes": sum(len(v) for v in outputs.values()),
        "uncompressedBytes": sum(r.get("outputBytes", 0) for r in per_proof.values()),
        "manifestRecords": len(records), "manifestFailures": len(failures),
        "proofs": dict(sorted(per_proof.items())),
    }
    return new_manifest, outputs, report


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--plan", required=True)
    ap.add_argument("--plan-sha", default="")
    ap.add_argument("--artifacts", required=True)
    ap.add_argument("--content", required=True)
    ap.add_argument("--manifest", default="")
    ap.add_argument("--run-id", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    with open(a.plan, "rb") as f:
        raw = f.read()
    if a.plan_sha and sha256_bytes(raw) != a.plan_sha:
        print("collect: plan.json does not match the plan job's digest", file=sys.stderr)
        return 2
    plan = load_json(a.plan)
    if not all(valid_id(p) for p in plan["proofs"]):
        print("collect: plan has an invalid id", file=sys.stderr)
        return 2
    try:
        manifest, outputs, report = collect(plan, a.artifacts, a.content, load_json(a.manifest) if a.manifest else None, a.run_id)
    except ValueError as e:
        print("collect: " + str(e), file=sys.stderr)
        return 2
    os.makedirs(a.out, exist_ok=True)
    for name, data in outputs.items():
        with open(os.path.join(a.out, name), "wb") as f:
            f.write(data)
    write_json(os.path.join(a.out, "report-%s.json" % a.run_id), report)
    write_json(os.path.join(a.out, "manifest.json"), manifest)
    print("accepted %(accepted)d, failed %(failed)d, missing %(missing)d of %(planned)d planned; "
          "%(compressedBytes)d compressed bytes" % report)
    print("not reconciled with declarations.json: %d %s" % (len(report["notReconciled"]), report["notReconciled"][:10]))
    print("failures by phase: %s" % report["failuresByPhase"])
    for x in report["ignoredFiles"][:20]:
        print("ignored " + x)
    for x in report["problems"]:
        print("problem " + x)
    return 0


if __name__ == "__main__":
    sys.exit(main())
