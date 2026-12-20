"""Run one planned batch inside an extraction job (untrusted: Lean may run arbitrary code).

  python3 -I research/enrichment/run_batch.py --plan plan.json --batch N --up /opt/enrich/up \
      --fc-template /opt/enrich/fc --tools /opt/enrich/tools --content content --out out \
      [--sandbox-user enrich] [--proof-timeout 2400] [--extractor-revision SHA]

Proofs run one after another. Each runs as --sandbox-user (no sudo, cannot write the templates, the
upstream checkout, the toolchain, the content checkout or out/) in a fresh private workspace that is deleted
afterwards, together with every file and process that user left behind. A failed proof is recorded and the
batch continues. Past --deadline no new proof starts; those are left out (the next plan picks them up). Writes out/<id>.json or out/<id>.failed.json per proof, and out/report.json.
Without --sandbox-user (local tests only) proofs run as the current user.
"""
import argparse
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enrich_lib import (MAX_LOG, MAX_RECORD_BYTES, canonical, load_json, valid_id,  # noqa: E402
                        validate_record, write_json)

PHASES = {2: "check", 3: "pin", 64: "input", 124: "timeout", 137: "timeout"}
WS = "/tmp/enrich-ws"


def sudo(user, cmd, **kw):
    return subprocess.run(["sudo", "-n", "-u", user, "--"] + cmd, **kw) if user else subprocess.run(cmd, **kw)


def cleanup(user, ws):
    if user:
        subprocess.run(["sudo", "-n", "pkill", "-KILL", "-u", user], stderr=subprocess.DEVNULL)
        time.sleep(1)
        subprocess.run(["sudo", "-n", "rm", "-rf", "--one-file-system", ws])
        for d in ("/tmp", "/var/tmp", "/dev/shm"):
            subprocess.run(["sudo", "-n", "find", d, "-xdev", "-user", user, "-delete"], stderr=subprocess.DEVNULL)
    else:
        shutil.rmtree(ws, ignore_errors=True)


def prepare_workspace(user, ws, fc_template):
    """A private formal-conjectures project: the template's files without its packages, which are linked from the
    read-only template (Mathlib's prebuilt cache) instead of copied."""
    script = ('set -e; mkdir -p "$1/fc/.lake" "$1/home"; '
              '(cd "$2" && tar --exclude=./.lake/packages -cf - .) | tar -xf - -C "$1/fc"; '
              'ln -s "$2/.lake/packages" "$1/fc/.lake/packages"')
    r = sudo(user, ["bash", "-c", script, "prepare", ws, fc_template], capture_output=True, text=True)
    return r.returncode, r.stderr[-MAX_LOG:]


def free_disk():
    try:
        return shutil.disk_usage("/").free
    except OSError:
        return None


def read_small(path, limit=4096):
    try:
        with open(path, "rb") as f:
            return f.read(limit).decode("utf-8", "replace")
    except OSError:
        return ""


def same_bytes(a, b):
    try:
        with open(a, "rb") as fa, open(b, "rb") as fb:
            return fa.read() == fb.read()
    except OSError:
        return None


def run_proof(pid, info, a, plan):
    """Returns (record or None, failure or None, report entry)."""
    t0 = time.time()
    rep = {"proofId": pid}
    fail = lambda phase, exit_, log: (None, {"proofId": pid, "phase": phase, "exit": exit_, "log": log[-MAX_LOG:],
                                             "proofSha": info["proofSha"]}, dict(rep, status="failed", phase=phase,
                                                                                 totalSeconds=round(time.time() - t0, 1)))
    if not valid_id(pid):
        return fail("input", 64, "invalid proof id")
    cdir = os.path.join(a.content, "proofs", pid)
    for local, path in (("original.lean", "proofs/%s.lean" % pid), ("statement.lean", "statements/%s.lean" % pid)):
        planned = info["proofPath"] if local == "original.lean" else info["statementPath"]
        if planned != path:
            return fail("source", 0, "unexpected %s path %r" % (local, planned))
        same = same_bytes(os.path.join(cdir, local), os.path.join(a.up, path))
        if same is None:
            return fail("source", 0, "%s missing at the upstream snapshot" % path)
        if not same:
            return fail("source", 0, "%s at the upstream snapshot differs from content/proofs/%s/%s" % (path, pid, local))
    cleanup(a.sandbox_user, a.workspace)
    code, log = prepare_workspace(a.sandbox_user, a.workspace, a.fc_template)
    if code:
        cleanup(a.sandbox_user, a.workspace)
        return fail("workspace", code, log)
    decl = os.path.join(a.decl_dir, pid + ".json")
    env = ["env", "-i", "PATH=%s" % a.path, "ELAN_HOME=%s" % a.elan_home, "HOME=%s/home" % a.workspace, "TMPDIR=%s" % a.workspace,
           "LANG=C.UTF-8", "OMA_FC=%s/fc" % a.workspace, "EXTRACTOR_REVISION=%s" % a.extractor_revision,
           "ENRICH_TIMES_FILE=%s/times" % a.workspace, "GIT_CONFIG_COUNT=1", "GIT_CONFIG_KEY_0=safe.directory",
           "GIT_CONFIG_VALUE_0=*"]
    timer = ["/usr/bin/time", "-f", "%M", "-o", "%s/maxrss" % a.workspace] if a.measure_rss else []  # GNU time
    limit = a.proof_timeout if not a.deadline else max(60, int(min(a.proof_timeout, a.deadline - time.time() - 120)))
    cmd = env + timer + ["bash", os.path.join(a.tools, "enrich.sh"), a.up, pid, decl]
    part = os.path.join(a.out, pid + ".part")
    with open(part, "wb") as so, open(os.path.join(a.out, pid + ".stderr"), "wb") as se:
        p = subprocess.Popen((["sudo", "-n", "-u", a.sandbox_user, "--"] if a.sandbox_user else []) + cmd,
                             stdout=so, stderr=se, start_new_session=True)
        try:
            code = p.wait(timeout=limit)
        except subprocess.TimeoutExpired:
            code = 124
            if a.sandbox_user:  # sudo runs as root: stop the sandbox user's processes instead
                subprocess.run(["sudo", "-n", "pkill", "-KILL", "-u", a.sandbox_user], stderr=subprocess.DEVNULL)
            else:
                try:
                    os.killpg(p.pid, signal.SIGKILL)
                except OSError:
                    pass
            p.wait()
    times = dict(re.findall(r"\b(check|extract)=(\d+)\b", read_small(a.workspace + "/times")))
    rss = read_small(a.workspace + "/maxrss").strip().splitlines()
    rep.update({k + "Seconds": int(v) for k, v in times.items()})
    if rss and rss[-1].isdigit():
        rep["maxRssKb"] = int(rss[-1])
    cleanup(a.sandbox_user, a.workspace)
    err = read_small(os.path.join(a.out, pid + ".stderr"), 1 << 20)
    os.remove(os.path.join(a.out, pid + ".stderr"))
    rep["freeDiskBytes"] = free_disk()
    if code:
        os.remove(part)
        return fail(PHASES.get(code, "extract"), code, err)
    size = os.path.getsize(part)
    if size > MAX_RECORD_BYTES:
        os.remove(part)
        return fail("validate", 0, "output is %d bytes, over the limit" % size)
    with open(part, "rb") as f:
        raw = f.read()
    os.remove(part)
    try:
        rec = json.loads(raw)
    except ValueError:
        return fail("validate", 0, "output is not JSON")
    expect = dict(info, proofId=pid, upstreamRevision=plan["snapshot"]["upstreamRevision"],
                  declarations=load_json(os.path.join(cdir, "declarations.json"), {}))
    problems, _ = validate_record(rec, expect)
    if problems:
        return fail("validate", 0, "; ".join(problems))
    rep.update(status="ok", outputBytes=len(canonical(rec).encode("utf-8")), totalSeconds=round(time.time() - t0, 1))
    return rec, None, rep


def main(argv=None):
    ap = argparse.ArgumentParser()
    for k in ("--plan", "--up", "--fc-template", "--tools", "--content", "--out", "--decl-dir"):
        ap.add_argument(k, required=True)
    ap.add_argument("--batch", type=int, required=True)
    ap.add_argument("--sandbox-user", default="")
    ap.add_argument("--proof-timeout", type=int, default=2400)
    ap.add_argument("--extractor-revision", default="")
    ap.add_argument("--elan-home", default=os.environ.get("ELAN_HOME", ""))
    ap.add_argument("--path", default=os.environ.get("PATH", "/usr/bin:/bin"))
    ap.add_argument("--workspace", default=WS)
    ap.add_argument("--measure-rss", action="store_true", help="wrap each proof in GNU /usr/bin/time")
    ap.add_argument("--setup-seconds", type=float, default=None)
    ap.add_argument("--deadline", type=float, default=0, help="epoch seconds; start no proof after it (0: none)")
    a = ap.parse_args(argv)
    plan = load_json(a.plan)
    batch = next((b for b in plan["batches"] if b["index"] == a.batch), None)
    if batch is None:
        print("no batch %d in the plan" % a.batch, file=sys.stderr)
        return 2
    os.makedirs(a.out, exist_ok=True)
    report = {"batch": a.batch, "setupSeconds": a.setup_seconds, "freeDiskBytesAtStart": free_disk(), "proofs": []}
    t0 = time.time()
    for pid in batch["ids"]:
        if a.deadline and time.time() + 60 > a.deadline:
            report.setdefault("notStarted", []).append(pid)  # left for the next run, not a failure
            continue
        rec, failure, rep = run_proof(pid, plan["proofs"][pid], a, plan)
        if rec is not None:
            with open(os.path.join(a.out, pid + ".json"), "w", encoding="utf-8") as f:
                f.write(canonical(rec) + "\n")
        else:
            write_json(os.path.join(a.out, pid + ".failed.json"), failure)
        report["proofs"].append(rep)
        print("%s: %s%s (%.0fs)" % (pid, rep["status"], " at " + rep["phase"] if failure else "", rep["totalSeconds"]), flush=True)
    report["batchSeconds"] = round(time.time() - t0, 1)
    report["freeDiskBytesAtEnd"] = free_disk()
    write_json(os.path.join(a.out, "report.json"), report)
    return 0


if __name__ == "__main__":
    sys.exit(main())
