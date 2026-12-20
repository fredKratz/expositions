"""Verify a downloaded copy of the enrichment release against its manifest.

  python3 -I research/enrichment/verify_download.py <dir with manifest.json and shard-*.jsonl.gz>

Checks every shard's SHA-256 and proof ids, every record's line digest, and that every manifest record is
present exactly once in the shard the manifest names. Exit 1 on any problem.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enrich_lib import canonical, load_json, read_shard, sha256_bytes  # noqa: E402


def verify(d):
    m = load_json(os.path.join(d, "manifest.json"))
    if not isinstance(m, dict):
        return ["no readable manifest.json"], 0
    problems, seen = [], {}
    for name, s in sorted(m.get("shards", {}).items()):
        path = os.path.join(d, name)
        if not os.path.isfile(path):
            problems.append("%s: missing" % name)
            continue
        with open(path, "rb") as f:
            data = f.read()
        if sha256_bytes(data) != s.get("sha256"):
            problems.append("%s: checksum mismatch" % name)
            continue
        recs = read_shard(data)
        if [r["proofId"] for r in recs] != s.get("proofIds"):
            problems.append("%s: proof ids differ from the manifest" % name)
        for r in recs:
            seen.setdefault(r["proofId"], []).append((name, sha256_bytes(canonical(r).encode("utf-8"))))
    for pid, rec in sorted(m.get("records", {}).items()):
        hits = [h for h in seen.get(pid, []) if h[0] == rec.get("shard")]
        if len(hits) != 1:
            problems.append("%s: %d copies in %s" % (pid, len(hits), rec.get("shard")))
        elif hits[0][1] != rec.get("sha256"):
            problems.append("%s: record digest mismatch" % pid)
    return problems, len(m.get("records", {}))


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if len(argv) != 1:
        print(__doc__, file=sys.stderr)
        return 64
    problems, n = verify(argv[0])
    for p in problems:
        print(p)
    print("%d records, %d problems" % (n, len(problems)))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
