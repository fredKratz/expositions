"""Tests for the enrichment backfill (planner, batch runner, collector, workflow). Stdlib only:

  python3 -m unittest discover -s research/enrichment -p 'test_*.py'

The Lean side (Enrich.lean) is tested by tools/extract/test-enrich.sh.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import collect  # noqa: E402
import enrich_lib as L  # noqa: E402
import plan as P  # noqa: E402
import run_batch  # noqa: E402
import verify_download  # noqa: E402

UP = "a" * 40
REV = "b" * 40
FC = "c" * 40


def decl(pid, nodes):
    """declarations.json for nodes {id: (deps, typeInternal, valueInternal or None, typeExt, valueExt)}."""
    prem = sorted({x for v in nodes.values() for x in v[3] + (v[4] or [])})
    return {"proofId": pid, "extractorVersion": "0.1.0", "root": "OMA.solution", "premises": prem,
            "nodes": [{"id": k, "kind": "theorem", "statement": "s", "deps": sorted(v[0])} for k, v in sorted(nodes.items())]}


def record(pid, d, nodes, proof_sha, stmt_sha, decl_sha):
    ext = sorted({x for v in nodes.values() for x in v[3] + (v[4] or [])})
    out_nodes = []
    for k, (deps, ti, vi, te, ve) in sorted(nodes.items()):
        u = lambda i, e: {"internal": sorted(i), "external": sorted(e), "viaHelper": []}
        out_nodes.append({"id": k, "kind": "theorem", "leanKind": "theorem" if vi is not None else "axiom",
                          "namespace": k.rsplit(".", 1)[0], "private": False, "hasValue": vi is not None,
                          "usesInType": u(ti, te), "typeSize": 3,
                          "usesInValue": u(vi, ve) if vi is not None else None, "valueSize": 5 if vi is not None else None,
                          "sourceRange": {"startLine": 1, "endLine": 2}, "deps": sorted(deps)})
    return {"proofId": pid, "enrichmentVersion": L.ENRICHMENT_VERSION, "proofSha": proof_sha, "statementSha": stmt_sha,
            "declarationsSha": decl_sha, "leanVersion": "leanprover/lean4:v4.33.1", "mathlibRevision": "d" * 40,
            "formalConjecturesRevision": FC, "upstreamRevision": UP, "extractorRevision": REV, "root": "OMA.solution",
            "modules": [{"name": "Mathlib.Data.Nat", "origin": "mathlib"}], "externals": {x: 0 for x in ext},
            "generatedExternals": [], "nodes": out_nodes, "premises": ext}


# Two proofs: one with a single declaration, one with shared deps, type-only, value-only, both, and an axiom.
PROOFS = {
    "p-single": {"OMA.solution": ([], [], [], ["Nat"], ["trivial"])},
    "p-multi": {
        "X.P": ([], [], [], ["Nat"], ["True"]),
        "X.ax": (["X.P"], ["X.P"], None, ["Nat"], None),
        "X.tonly": (["X.P"], ["X.P"], [], ["Nat"], ["trivial"]),
        "X.vonly": (["X.tonly"], [], ["X.tonly"], ["Nat"], ["Nat.lt"]),
        "OMA.solution": (["X.P", "X.ax", "X.tonly"], ["X.P"], ["X.P", "X.ax", "X.tonly"], ["And"], ["And.intro"]),
    },
}


class Corpus:
    """A temporary content/ tree plus an upstream snapshot with the same proof files."""

    def __init__(self, extra=True):
        self.root = tempfile.mkdtemp()
        self.content = os.path.join(self.root, "content")
        self.up = os.path.join(self.root, "up")
        os.makedirs(os.path.join(self.up, "proofs"))
        os.makedirs(os.path.join(self.up, "statements"))
        for pid, nodes in PROOFS.items():
            self.add(pid, nodes)
        if extra:
            self.add_dir("p-withdrawn", {"withdrawn": {"reason": "x", "date": "2026-01-01"}}, with_decl=True)
            self.add_dir("p-nodecl", {}, with_decl=False)

    def add_dir(self, pid, src_extra, with_decl):
        d = os.path.join(self.content, "proofs", pid)
        os.makedirs(d)
        src = {"id": pid, "proofPath": "proofs/%s.lean" % pid, "statementPath": "statements/%s.lean" % pid}
        src.update(src_extra)
        L.write_json(os.path.join(d, "source.json"), src)
        for f, text in (("original.lean", "proof %s\n" % pid), ("statement.lean", "statement %s\n" % pid)):
            with open(os.path.join(d, f), "w") as fh:
                fh.write(text)
        for f, sub in (("original.lean", "proofs"), ("statement.lean", "statements")):
            shutil.copy(os.path.join(d, f), os.path.join(self.up, sub, pid + ".lean"))
        return d

    def add(self, pid, nodes):
        d = self.add_dir(pid, {}, with_decl=True)
        with open(os.path.join(d, "declarations.json"), "w") as fh:
            json.dump(decl(pid, nodes), fh, indent=2)

    def shas(self, pid):
        d = os.path.join(self.content, "proofs", pid)
        return (L.sha256_file(os.path.join(d, "original.lean")), L.sha256_file(os.path.join(d, "statement.lean")),
                L.declarations_sha(os.path.join(d, "declarations.json")))

    def record(self, pid):
        return record(pid, None, PROOFS[pid], *self.shas(pid))

    def plan(self, manifest=None, **kw):
        return P.make_plan(self.content, manifest, UP, REV, **kw)

    def close(self):
        shutil.rmtree(self.root, ignore_errors=True)


def write_artifacts(root, plan, records=(), failures=(), extra=()):
    for b in plan["batches"]:
        d = os.path.join(root, "enrich-batch-%d" % b["index"])
        os.makedirs(d, exist_ok=True)
        for r in records:
            if r["proofId"] in b["ids"]:
                with open(os.path.join(d, r["proofId"] + ".json"), "w") as f:
                    f.write(L.canonical(r))
        for pid, phase in failures:
            if pid in b["ids"]:
                L.write_json(os.path.join(d, pid + ".failed.json"), {"proofId": pid, "phase": phase, "exit": 2, "log": "no"})
        L.write_json(os.path.join(d, "report.json"), {"setupSeconds": 100, "proofs": [{"proofId": i, "totalSeconds": 10} for i in b["ids"]]})
        for name in extra:
            with open(os.path.join(d, name), "w") as f:
                f.write("x")


class LibTest(unittest.TestCase):
    def test_ids(self):
        for ok in ("arxiv-1801.06737", "oeis-a1", "A_b.c-d"):
            self.assertTrue(L.valid_id(ok))
        for bad in ("", ".hidden", "../x", "a/b", "a b", "a..b", "-x", "x" * 201, None, 3):
            self.assertFalse(L.valid_id(bad), bad)

    def test_shard_is_deterministic_and_sorted(self):
        rs = [{"proofId": "b", "x": [1]}, {"proofId": "a", "y": "é"}]
        self.assertEqual(L.shard_bytes(rs), L.shard_bytes(list(reversed(rs))))
        self.assertEqual([r["proofId"] for r in L.read_shard(L.shard_bytes(rs))], ["a", "b"])

    @unittest.skipUnless(shutil.which("jq"), "jq not installed")
    def test_declarations_sha_matches_the_jq_recipe(self):
        root = os.path.join(REPO, "content", "proofs")
        ids = sorted(os.listdir(root))[::400] if os.path.isdir(root) else []
        for pid in ids:
            path = os.path.join(root, pid, "declarations.json")
            if not os.path.exists(path):
                continue
            jq = subprocess.run(["jq", "-cjS", ".", path], capture_output=True, check=True).stdout
            self.assertEqual(L.declarations_sha(path), L.sha256_bytes(jq), pid)


class ValidateTest(unittest.TestCase):
    def setUp(self):
        self.c = Corpus(extra=False)

    def tearDown(self):
        self.c.close()

    def expect(self, pid):
        p, s, d = self.c.shas(pid)
        return {"proofId": pid, "proofSha": p, "statementSha": s, "declarationsSha": d, "upstreamRevision": UP,
                "declarations": L.load_json(os.path.join(self.c.content, "proofs", pid, "declarations.json"))}

    def test_valid_records_reconcile(self):
        for pid in PROOFS:
            probs, rc = L.validate_record(self.c.record(pid), self.expect(pid))
            self.assertEqual((probs, rc), ([], []), pid)

    def test_type_only_value_only_both_and_unavailable(self):
        r = {n["id"]: n for n in self.c.record("p-multi")["nodes"]}
        self.assertIn("X.P", r["X.tonly"]["usesInType"]["internal"])
        self.assertNotIn("X.P", r["X.tonly"]["usesInValue"]["internal"])
        self.assertEqual(r["X.vonly"]["usesInType"]["internal"], [])
        self.assertIn("X.P", r["OMA.solution"]["usesInType"]["internal"])
        self.assertIn("X.P", r["OMA.solution"]["usesInValue"]["internal"])
        self.assertIsNone(r["X.ax"]["usesInValue"])
        self.assertEqual(r["X.P"]["usesInValue"]["internal"], [])  # a value with no internal references

    def test_mismatched_digests_and_snapshot(self):
        for key in ("proofSha", "statementSha", "declarationsSha", "upstreamRevision"):
            rec = self.c.record("p-multi")
            rec[key] = "0" * (64 if key != "upstreamRevision" else 40)
            probs, _ = L.validate_record(rec, self.expect("p-multi"))
            self.assertTrue(any(key in p for p in probs), (key, probs))

    def test_wrong_id_and_unexpected_fields(self):
        rec = dict(self.c.record("p-multi"), proofId="p-single", extra=1)
        probs, _ = L.validate_record(rec, self.expect("p-multi"))
        self.assertTrue(any("proofId" in p for p in probs))
        self.assertTrue(any("unexpected" in p for p in probs))

    def test_inconsistent_graph_is_rejected(self):
        rec = self.c.record("p-multi")
        rec["nodes"][0]["deps"] = ["X.vonly"]  # not the union of type and value internals
        probs, _ = L.validate_record(rec, self.expect("p-multi"))
        self.assertTrue(any("reconcile" in p for p in probs))
        rec = self.c.record("p-multi")
        rec["nodes"][1]["usesInValue"] = {"internal": [], "external": [], "viaHelper": []}  # axiom says hasValue false
        probs, _ = L.validate_record(rec, self.expect("p-multi"))
        self.assertTrue(probs)
        rec = self.c.record("p-multi")
        rec["nodes"][0]["usesInType"]["external"] = ["Z", "A"]  # unsorted
        self.assertTrue(L.validate_record(rec, self.expect("p-multi"))[0])

    def test_difference_from_declarations_is_reported_not_hidden(self):
        e = self.expect("p-multi")
        e["declarations"]["nodes"][0]["deps"] = ["X.ax"]
        probs, rc = L.validate_record(self.c.record("p-multi"), e)
        self.assertEqual(probs, [])
        self.assertTrue(any("deps differ" in x for x in rc))


class PlanTest(unittest.TestCase):
    def setUp(self):
        self.c = Corpus()

    def tearDown(self):
        self.c.close()

    def test_inventory_and_exclusions(self):
        os.makedirs(os.path.join(self.c.content, "proofs", "bad id"))
        p = self.c.plan()
        self.assertEqual(sorted(p["proofs"]), ["p-multi", "p-single"])
        self.assertEqual(p["excluded"]["p-withdrawn"], "withdrawn")
        self.assertIn("declarations.json", p["excluded"]["p-nodecl"])
        self.assertEqual(p["excluded"]["bad id"], "invalid id")
        self.assertEqual(p["counts"]["proofDirectories"], 5)

    def test_deterministic(self):
        self.assertEqual(L.canonical(self.c.plan()), L.canonical(self.c.plan()))

    def test_input_validation(self):
        for kw in ({"batch_size": 0}, {"max_parallel": 21}, {"limit": -1}, {"proof_id": "../x"},
                   {"proof_id": "p-multi", "limit": 1}, {"proof_id": "p-nodecl"}, {"proof_id": "nope"}):
            with self.assertRaises(ValueError, msg=kw):
                self.c.plan(**kw)
        with self.assertRaises(ValueError):
            P.make_plan(self.c.content, None, "not-a-sha", REV)

    def test_single_proof_and_limit(self):
        self.assertEqual(list(self.c.plan(proof_id="p-single")["proofs"]), ["p-single"])
        self.assertEqual(len(self.c.plan(limit=1)["proofs"]), 1)
        self.assertEqual(list(self.c.plan(limit=1)["proofs"]), ["p-single"])  # the one-declaration proof comes first

    def test_balance(self):
        items = [{"id": "p%03d" % i, "weight": float(1 + (i * 37) % 11)} for i in range(95)] + [{"id": "huge", "weight": 500.0}]
        bs = P.balance(items, 20)
        ids = [i for b in bs for i in b["ids"]]
        self.assertEqual(sorted(ids), sorted(x["id"] for x in items))  # each proof exactly once
        self.assertTrue(all(len(b["ids"]) <= 20 for b in bs))
        self.assertEqual([b for b in bs if b["isolated"]][0]["ids"], ["huge"])
        regular = [b["weight"] for b in bs if not b["isolated"]]
        self.assertLess(max(regular) - min(regular), 12)  # LPT keeps batches within one item's weight
        self.assertEqual([b["index"] for b in bs], list(range(len(bs))))

    def test_wave_cap(self):
        items = [{"id": "p%04d" % i, "weight": 1.0} for i in range(L.MAX_BATCHES * 2 + 5)]
        self.assertLessEqual(len(P.balance(items, 2)), L.MAX_BATCHES + 3)

    def test_empty_plan(self):
        p = P.make_plan(self.c.content, None, UP, REV, proof_id="p-single")
        self.assertEqual(len(p["batches"]), 1)
        m = {"snapshot": {"upstreamRevision": UP}, "records": {}}
        for pid in PROOFS:
            ps, ss, ds = self.c.shas(pid)
            m["records"][pid] = {"enrichmentVersion": L.ENRICHMENT_VERSION, "proofSha": ps, "statementSha": ss,
                                 "declarationsSha": ds, "upstreamRevision": UP}
        p = self.c.plan(m)
        self.assertEqual((p["batches"], p["counts"]["upToDate"]), ([], 2))
        self.assertEqual(len(self.c.plan(m, force=True)["proofs"]), 2)

    def test_snapshot_is_kept_from_the_manifest(self):
        p = P.make_plan(self.c.content, {"snapshot": {"upstreamRevision": "e" * 40}}, UP, REV)
        self.assertEqual(p["snapshot"]["upstreamRevision"], "e" * 40)
        self.assertFalse(p["snapshot"]["newSnapshot"])


class EndToEndTest(unittest.TestCase):
    """plan -> run_batch (fake enrich.sh, no sandbox) -> collect -> plan again."""

    def setUp(self):
        self.c = Corpus()
        self.tools = os.path.join(self.c.root, "tools")
        os.makedirs(self.tools)
        with open(os.path.join(self.tools, "enrich.sh"), "w") as f:
            # Replays <id>.out and exits with <id>.exit; a proof that "misbehaves" can also try to write elsewhere.
            f.write('#!/usr/bin/env bash\nH="$(dirname "$0")"\necho "check=3 extract=4" > "$ENRICH_TIMES_FILE"\n'
                    '[ -f "$H/$2.sleep" ] && sleep "$(cat "$H/$2.sleep")"\n'
                    'cat "$H/$2.out" 2>/dev/null; exit "$(cat "$H/$2.exit" 2>/dev/null || echo 0)"\n')
        self.decl_dir = os.path.join(self.c.root, "decl")
        os.makedirs(self.decl_dir)
        for pid in PROOFS:
            shutil.copy(os.path.join(self.c.content, "proofs", pid, "declarations.json"), os.path.join(self.decl_dir, pid + ".json"))
            self.fake(pid, L.canonical(self.c.record(pid)), 0)

    def tearDown(self):
        self.c.close()

    def fake(self, pid, out, exit_):
        with open(os.path.join(self.tools, pid + ".out"), "w") as f:
            f.write(out)
        with open(os.path.join(self.tools, pid + ".exit"), "w") as f:
            f.write(str(exit_))

    def run_plan(self, plan, extra=()):
        pf = os.path.join(self.c.root, "plan.json")
        with open(pf, "w") as f:
            f.write(L.canonical(plan))
        art = tempfile.mkdtemp(dir=self.c.root)
        for b in plan["batches"]:
            out = os.path.join(art, "enrich-batch-%d" % b["index"])
            rc = run_batch.main(["--plan", pf, "--batch", str(b["index"]), "--up", self.c.up, "--fc-template", self.c.up,
                                 "--tools", self.tools, "--content", self.c.content, "--out", out, "--decl-dir", self.decl_dir,
                                 "--workspace", os.path.join(self.c.root, "ws"), "--extractor-revision", REV] + list(extra))
            self.assertEqual(rc, 0)
        return pf, art

    def collect(self, pf, art, manifest, run_id="11"):
        return collect.collect(L.load_json(pf), art, self.c.content, manifest, run_id)

    def test_full_cycle_then_empty_plan(self):
        plan = self.c.plan(batch_size=1)
        pf, art = self.run_plan(plan)
        self.assertTrue(os.path.exists(os.path.join(art, "enrich-batch-0", "report.json")))
        m, outputs, rep = self.collect(pf, art, None)
        self.assertEqual((rep["accepted"], rep["failed"], rep["missing"]), (2, 0, 0))
        self.assertEqual(rep["notReconciled"], [])
        self.assertEqual(sorted(m["records"]), ["p-multi", "p-single"])
        for name, data in outputs.items():
            self.assertEqual(m["shards"][name]["sha256"], L.sha256_bytes(data))
            for r in L.read_shard(data):
                self.assertEqual(m["records"][r["proofId"]]["sha256"], L.sha256_bytes(L.canonical(r).encode()))
        self.assertEqual(self.c.plan(m)["batches"], [])  # a completed run plans nothing
        # A downloaded copy verifies, and a corrupted shard does not.
        dl = tempfile.mkdtemp(dir=self.c.root)
        L.write_json(os.path.join(dl, "manifest.json"), m)
        for name, data in outputs.items():
            with open(os.path.join(dl, name), "wb") as f:
                f.write(data)
        self.assertEqual(verify_download.verify(dl), ([], 2))
        with open(os.path.join(dl, sorted(outputs)[0]), "ab") as f:
            f.write(b"x")
        self.assertTrue(verify_download.verify(dl)[0])
        # Collecting the same artifacts again is idempotent.
        m2, outputs2, _ = self.collect(pf, art, m)
        self.assertEqual((L.canonical(m2), outputs2), (L.canonical(m), outputs))
        # Changing one proof's source invalidates only that proof.
        with open(os.path.join(self.c.content, "proofs", "p-single", "original.lean"), "a") as f:
            f.write("-- edited\n")
        self.assertEqual(list(self.c.plan(m)["proofs"]), ["p-single"])

    def test_failures_continue_and_retry_selectively(self):
        self.fake("p-single", "", 2)  # rejected by check.sh
        plan = self.c.plan(batch_size=2)
        pf, art = self.run_plan(plan)
        failed = L.load_json(os.path.join(art, "enrich-batch-0", "p-single.failed.json"))
        self.assertEqual((failed["phase"], failed["exit"]), ("check", 2))
        self.assertTrue(os.path.exists(os.path.join(art, "enrich-batch-0", "p-multi.json")))  # the batch went on
        m, _, rep = self.collect(pf, art, None)
        self.assertEqual(rep["failuresByPhase"], {"check": 1})
        self.assertEqual(m["failures"]["p-single"]["attempts"], 1)
        self.assertEqual(list(self.c.plan(m)["proofs"]), ["p-single"])  # only the failure is retried
        for _ in range(2):
            m, _, _ = self.collect(pf, art, m, run_id="12")
        self.assertEqual(m["failures"]["p-single"]["attempts"], 3)
        p = self.c.plan(m)
        self.assertEqual((p["batches"], p["gaveUp"]), ([], ["p-single"]))  # capped
        self.assertEqual(list(self.c.plan(m, proof_id="p-single")["proofs"]), ["p-single"])  # retry by hand

    def test_invalid_output_and_source_mismatch(self):
        self.fake("p-single", "{not json", 0)
        with open(os.path.join(self.c.up, "proofs", "p-multi.lean"), "a") as f:
            f.write("changed upstream\n")
        pf, art = self.run_plan(self.c.plan(batch_size=2))
        d = os.path.join(art, "enrich-batch-0")
        self.assertEqual(L.load_json(os.path.join(d, "p-single.failed.json"))["phase"], "validate")
        self.assertEqual(L.load_json(os.path.join(d, "p-multi.failed.json"))["phase"], "source")

    def test_timeout_and_deadline(self):
        with open(os.path.join(self.tools, "p-multi.sleep"), "w") as f:
            f.write("30")
        plan = self.c.plan(batch_size=2)
        pf, art = self.run_plan(plan, ["--proof-timeout", "1"])
        self.assertEqual(L.load_json(os.path.join(art, "enrich-batch-0", "p-multi.failed.json"))["phase"], "timeout")
        pf, art = self.run_plan(plan, ["--deadline", "1"])  # long past: nothing starts
        rep = L.load_json(os.path.join(art, "enrich-batch-0", "report.json"))
        self.assertEqual(sorted(rep["notStarted"]), ["p-multi", "p-single"])
        m, _, r = self.collect(pf, art, None)
        self.assertEqual((r["missing"], m["failures"]), (2, {}))  # missing is not a failed attempt

    def test_collector_rejects_tampering(self):
        plan = self.c.plan(batch_size=1)
        pf, art = self.run_plan(plan)
        b_single = next(b["index"] for b in plan["batches"] if b["ids"] == ["p-single"])
        b_multi = next(b["index"] for b in plan["batches"] if b["ids"] == ["p-multi"])
        # A record placed in another proof's batch, a stray file, and a record alongside a failure.
        shutil.copy(os.path.join(art, "enrich-batch-%d" % b_multi, "p-multi.json"), os.path.join(art, "enrich-batch-%d" % b_single, "p-multi.json"))
        with open(os.path.join(art, "enrich-batch-%d" % b_single, "evil.sh"), "w") as f:
            f.write("rm -rf /")
        L.write_json(os.path.join(art, "enrich-batch-%d" % b_multi, "p-multi.failed.json"), {"phase": "check"})
        m, _, rep = self.collect(pf, art, None)
        self.assertEqual(sorted(m["records"]), ["p-single"])
        self.assertIn("both", m["failures"]["p-multi"]["log"])
        self.assertEqual(len(rep["ignoredFiles"]), 2)

    def test_collector_recomputes_digests(self):
        rec = self.c.record("p-single")
        rec["declarationsSha"] = "0" * 64
        self.fake("p-single", L.canonical(rec), 0)
        plan = self.c.plan(proof_id="p-single")
        pf, art = self.run_plan(plan)
        os.remove(os.path.join(art, "enrich-batch-0", "p-single.failed.json"))  # the job caught it; skip that check
        with open(os.path.join(art, "enrich-batch-0", "p-single.json"), "w") as f:
            f.write(L.canonical(rec))
        m, _, rep = self.collect(pf, art, None)
        self.assertEqual(m["records"], {})
        self.assertEqual(m["failures"]["p-single"]["phase"], "collect")

    def test_partial_batches_and_recovery(self):
        plan = self.c.plan(batch_size=1)
        pf, art = self.run_plan(plan)
        b_multi = next(b["index"] for b in plan["batches"] if b["ids"] == ["p-multi"])
        shutil.rmtree(os.path.join(art, "enrich-batch-%d" % b_multi))  # that job was cancelled / its artifact expired
        m, _, rep = self.collect(pf, art, None)
        self.assertEqual((rep["accepted"], rep["missingIds"]), (1, ["p-multi"]))
        self.assertEqual(list(self.c.plan(m)["proofs"]), ["p-multi"])  # resume picks up only the missing one

    def test_snapshot_mismatch_refused(self):
        plan = self.c.plan()
        pf, art = self.run_plan(plan)
        with self.assertRaises(ValueError):
            self.collect(pf, art, {"snapshot": {"upstreamRevision": "e" * 40}})


class WorkflowTest(unittest.TestCase):
    def setUp(self):
        with open(os.path.join(REPO, ".github", "workflows", "enrich.yml")) as f:
            self.wf = f.read()
        self.jobs = {}
        parts = self.wf.split("\njobs:\n")[1]
        for chunk in ("\n" + parts).split("\n  ")[1:]:
            if chunk and not chunk.startswith(" "):
                name = chunk.split(":")[0]
                self.jobs.setdefault(name, "")
            self.jobs[name] += "\n  " + chunk

    def test_manual_dispatch_only(self):
        head = self.wf.split("\njobs:\n")[0]
        trig = head.split("\non:\n")[1].split("\npermissions:")[0]
        self.assertIn("workflow_dispatch:", trig)
        for t in ("push:", "schedule:", "pull_request", "workflow_run", "release:"):
            self.assertNotIn(t, trig)
        for i in ("batch_size", "max_parallel", "limit", "force", "proof_id", "dry_run"):
            self.assertIn("      %s:" % i, trig)

    def test_untrusted_job_is_read_only(self):
        x = self.jobs["extract"]
        self.assertIn("contents: read", x)
        self.assertNotIn(": write", x)
        self.assertNotIn("secrets.", x)
        self.assertNotIn("github.token", x)
        self.assertIn("fail-fast: false", x)
        self.assertIn("--sandbox-user enrich", x)

    def test_only_collect_writes_and_nothing_deploys(self):
        self.assertEqual([j for j, t in self.jobs.items() if "contents: write" in t], ["collect"])
        for bad in ("secrets.", "wrangler", "CLOUDFLARE", "DESK", "git push", "pnpm", "cache:", "workflow run"):
            self.assertNotIn(bad, self.wf, bad)
        self.assertEqual(self.wf.count("persist-credentials: false"), self.wf.count("actions/checkout@"))

    def test_inputs_reach_scripts_only_through_env(self):
        for job in self.jobs.values():
            for run in job.split("run: |")[1:]:
                body = run.split("\n      - ")[0]
                self.assertNotIn("${{ inputs.", body)

    def test_no_overlap_and_manifest_last(self):
        self.assertIn("group: enrich", self.wf)
        self.assertIn("cancel-in-progress: false", self.wf)
        pub = self.jobs["collect"]
        self.assertLess(pub.index("publish/shard-"), pub.index("publish/manifest.json"))


if __name__ == "__main__":
    unittest.main()
