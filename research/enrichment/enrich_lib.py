"""Shared helpers for the one-off enrichment backfill (stdlib only; run with python3 -I).

Nothing here executes artifact contents: records are parsed as JSON and checked field by field.
"""
import gzip
import hashlib
import io
import json
import os
import re

ENRICHMENT_VERSION = "0.1.0"
RELEASE_TAG = "enrichment-v" + ENRICHMENT_VERSION
ID_RE = re.compile(r"^[A-Za-z0-9][A-Za-z0-9._-]{0,199}$")
SHA_RE = re.compile(r"^[0-9a-f]{64}$")
REV_RE = re.compile(r"^[0-9a-f]{40}$")
MAX_ATTEMPTS = 3
MAX_RECORD_BYTES = 64 * 1024 * 1024
MAX_LOG = 4000
MAX_BATCHES = 256  # GitHub's matrix limit per run


def valid_id(s):
    return isinstance(s, str) and bool(ID_RE.match(s)) and ".." not in s


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_file(path):
    with open(path, "rb") as f:
        return sha256_bytes(f.read())


def canonical(value):
    """Sorted keys, no whitespace, UTF-8 kept: the bytes of `jq -cjS .` for the JSON in this repository."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def declarations_sha(path):
    """The digest structures pin as declarationsSha (join.txt: jq -cjS . declarations.json | sha256sum)."""
    with open(path, encoding="utf-8") as f:
        return sha256_bytes(canonical(json.load(f)).encode("utf-8"))


def load_json(path, default=None):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return default


def write_json(path, value):
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(json.dumps(value, sort_keys=True, indent=1, ensure_ascii=False) + "\n")
    os.replace(tmp, path)


def gzip_deterministic(data):
    """gzip with no file name and mtime 0, so equal input gives equal bytes."""
    buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=buf, mtime=0, compresslevel=9) as g:
        g.write(data)
    return buf.getvalue()


def shard_bytes(records):
    """One canonical JSON line per record, sorted by proofId, gzipped deterministically."""
    lines = [canonical(r) for r in sorted(records, key=lambda r: r["proofId"])]
    return gzip_deterministic(("\n".join(lines) + "\n").encode("utf-8"))


def read_shard(data):
    return [json.loads(line) for line in gzip.decompress(data).decode("utf-8").splitlines() if line]


# ---- record validation ----------------------------------------------------------------------

_USES_KEYS = {"internal", "external", "viaHelper"}
_NODE_KEYS = {"id", "kind", "leanKind", "namespace", "private", "hasValue", "usesInType", "usesInValue",
              "typeSize", "valueSize", "sourceRange", "deps"}
_TOP_KEYS = {"proofId", "enrichmentVersion", "proofSha", "declarationsSha", "statementSha", "leanVersion",
             "mathlibRevision", "formalConjecturesRevision", "upstreamRevision", "extractorRevision", "root",
             "modules", "externals", "generatedExternals", "nodes", "premises"}
_ORIGINS = {"statement", "formalConjectures", "mathlib", "leanCore", "dependency"}


def _sorted_names(v):
    return isinstance(v, list) and all(isinstance(x, str) and x for x in v) and v == sorted(set(v))


def _nat(v):
    return isinstance(v, int) and not isinstance(v, bool) and v >= 0


def validate_record(rec, expect):
    """Problems with one enrichment record (empty list: valid).

    expect: {proofId, proofSha, statementSha, declarationsSha, declarations (parsed declarations.json),
             upstreamRevision}. Returns (problems, reconciliation) where reconciliation lists the ways the
    enriched graph differs from declarations.json (empty: identical ids, root and deps).
    """
    p = []
    if not isinstance(rec, dict):
        return ["record is not an object"], []
    missing = _TOP_KEYS - rec.keys()
    extra = rec.keys() - _TOP_KEYS
    if missing:
        p.append("missing fields: " + ", ".join(sorted(missing)))
    if extra:
        p.append("unexpected fields: " + ", ".join(sorted(extra)))
    if missing:
        return p, []
    if rec["proofId"] != expect["proofId"]:
        p.append("proofId %r, expected %r" % (rec["proofId"], expect["proofId"]))
    if rec["enrichmentVersion"] != ENRICHMENT_VERSION:
        p.append("enrichmentVersion %r" % rec["enrichmentVersion"])
    for k in ("proofSha", "statementSha", "declarationsSha"):
        if rec[k] != expect[k]:
            p.append("%s does not match the snapshot" % k)
    if rec["upstreamRevision"] != expect["upstreamRevision"]:
        p.append("upstreamRevision is not the run's snapshot")
    for k in ("mathlibRevision", "formalConjecturesRevision", "extractorRevision"):
        if not (isinstance(rec[k], str) and REV_RE.match(rec[k])):
            p.append("%s is not a commit" % k)
    if not (isinstance(rec["leanVersion"], str) and rec["leanVersion"].startswith("leanprover/lean4:")):
        p.append("leanVersion")
    mods = rec["modules"]
    if not (isinstance(mods, list) and all(isinstance(m, dict) and set(m) == {"name", "origin"}
                                           and isinstance(m["name"], str) and m["origin"] in _ORIGINS for m in mods)):
        p.append("modules")
        mods = []
    elif [m["name"] for m in mods] != sorted({m["name"] for m in mods}):
        p.append("modules not sorted and unique")
    ext = rec["externals"]
    if not (isinstance(ext, dict) and all(isinstance(k, str) and (v is None or (_nat(v) and v < len(mods)))
                                          for k, v in ext.items())):
        p.append("externals")
        ext = {}
    if not _sorted_names(rec["generatedExternals"]) or set(rec["generatedExternals"]) - ext.keys():
        p.append("generatedExternals")
    if not _sorted_names(rec["premises"]):
        p.append("premises")
    nodes = rec["nodes"]
    if not isinstance(nodes, list):
        return p + ["nodes"], []
    ids = []
    used_ext = set()
    for n in nodes:
        if not isinstance(n, dict) or not (_NODE_KEYS <= n.keys() <= _NODE_KEYS | {"constructors"}):
            p.append("node fields")
            continue
        nid = n["id"]
        ids.append(nid)
        if n["kind"] not in ("theorem", "def", "other") or not isinstance(n["leanKind"], str):
            p.append("%s: kind" % nid)
        if not isinstance(n["private"], bool) or not isinstance(n["hasValue"], bool) or not isinstance(n["namespace"], str):
            p.append("%s: flags" % nid)
        if not _nat(n["typeSize"]):
            p.append("%s: typeSize" % nid)
        for key in ("usesInType", "usesInValue"):
            u = n[key]
            if key == "usesInValue" and u is None:
                if n["hasValue"] or n["valueSize"] is not None:
                    p.append("%s: hasValue/valueSize disagree with usesInValue" % nid)
                continue
            if not (isinstance(u, dict) and set(u) == _USES_KEYS and all(_sorted_names(u[x]) for x in _USES_KEYS)):
                p.append("%s: %s" % (nid, key))
                continue
            if set(u["viaHelper"]) - set(u["internal"]) - set(u["external"]):
                p.append("%s: %s.viaHelper outside the reached sets" % (nid, key))
            used_ext.update(u["external"])
        if n["usesInValue"] is not None and not (n["hasValue"] and _nat(n["valueSize"])):
            p.append("%s: valueSize" % nid)
        if "constructors" in n and not _sorted_names(n["constructors"]):
            p.append("%s: constructors" % nid)
        sr = n["sourceRange"]
        if sr is not None and not (isinstance(sr, dict) and set(sr) == {"startLine", "endLine"} and _nat(sr["startLine"])
                                   and _nat(sr["endLine"]) and sr["startLine"] <= sr["endLine"]):
            p.append("%s: sourceRange" % nid)
        if not _sorted_names(n["deps"]):
            p.append("%s: deps" % nid)
    if len(ids) != len(set(ids)):
        p.append("duplicate node ids")
    if used_ext - ext.keys():
        p.append("externals table misses %d referenced constants" % len(used_ext - ext.keys()))
    if p:
        return p, []
    # Internal consistency, as test-enrich.sh checks it on the fixtures.
    idset = set(ids)
    for n in nodes:
        union = set(n["usesInType"]["internal"]) | set((n["usesInValue"] or {}).get("internal", []))
        union |= set(n.get("constructors", [])) & idset
        if sorted(union) != n["deps"]:
            p.append("%s: type and value internals do not reconcile with deps" % n["id"])
    if sorted(used_ext) != rec["premises"]:
        p.append("type and value externals do not reconcile with premises")
    # Against declarations.json: same ids, root and deps (statement text is not repeated here).
    d = expect["declarations"]
    rc = []
    if rec["root"] != d.get("root"):
        rc.append("root %r vs %r" % (rec["root"], d.get("root")))
    have = {n["id"]: n["deps"] for n in nodes}
    want = {n["id"]: sorted(n["deps"]) for n in d.get("nodes", [])}
    if set(have) != set(want):
        rc.append("nodes: %d only enriched, %d only in declarations.json" % (len(set(have) - set(want)), len(set(want) - set(have))))
    changed = sorted(k for k in set(have) & set(want) if have[k] != want[k])
    if changed:
        rc.append("deps differ for %d nodes (first: %s)" % (len(changed), changed[0]))
    if rec["premises"] != sorted(d.get("premises", [])):
        rc.append("premises differ")
    return p, rc
