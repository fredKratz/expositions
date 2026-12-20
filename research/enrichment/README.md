# Enrichment backfill (one-off research run)

For every declaration of every extracted proof, this records which constants appear in its **statement**
(elaborated type) and which appear in its **proof or definition** (elaborated value). Format:
[tools/extract/ENRICH.md](../../tools/extract/ENRICH.md). The data is kept so the declarations can later be linked
to the SciLib Mathlib RDF graph; it is not used by the site.

It is separate from normal extraction: `extract.yml`, `Dump.lean` and every `declarations.json` are unchanged,
and nothing here pushes to the repository, calls the desk, or touches Cloudflare.

## Pieces

| file | role |
|---|---|
| `tools/extract/Enrich.lean`, `enrich.sh` | the Lean extractor and its per-proof wrapper (same checks as `extract.sh`) |
| `.github/workflows/enrich.yml` | manual workflow: `plan` → `extract` (matrix, untrusted) → `collect` (trusted) |
| `plan.py` | eligible proofs, minus those already done; balanced batches |
| `run_batch.py` | runs one batch inside an extraction job, one proof at a time, each in a sandbox |
| `collect.py` | validates artifacts against the frozen plan; writes shards, report and manifest |
| `enrich_lib.py` | ids, digests, deterministic shards, record validation |
| `test_enrichment.py` | unit and end-to-end tests (stdlib only) |

## Where the results live

The GitHub Release **`enrichment-v0.1.0`** (a pre-release, made by the default token). Its assets:

- `shard-<run>-<batch>.jsonl.gz`: one canonical JSON record per line, sorted by proof id, gzipped
  deterministically. Each shard can be downloaded alone.
- `report-<run>.json`: the run's execution report: timings, memory, disk, sizes and failures. Timings stay out of the records.
- `manifest.json`: the durable state. Per proof, it gives the shard holding the record, the record's SHA-256, its digests and pins, and whether it reconciles with `declarations.json`.
  It also lists failures with attempt counts, per-proof timings (used to plan later runs), and every shard's checksum and proof ids.
  The manifest is uploaded last, which makes it the commit point.

Why a release:

- **Nothing deploys.** `site.yml` deploys on every push to `main`, so results committed there would trigger a deploy.
  No workflow here runs on `release`, `create` or tag events. Releases made with the default token start no workflow anyway.
  The site's Pages project receives direct uploads from `site.yml` and has no Git integration, so releases and tags never build it.
- **Fewer files.** About 200 compressed shards beat 3,900 JSON files in git.

## Trust boundary

- **`extract` jobs:** they hold `contents: read` only, no secrets, no GitHub cache and no persisted checkout credentials.
  Each proof runs as the unprivileged `enrich` user, which has no sudo.
  - It works in a fresh private workspace, `/tmp/enrich-ws`, and its environment is cleared.
  - The toolchain, the upstream snapshot, the formal-conjectures and Mathlib template, the content checkout and `out/` all belong to the runner user, and `enrich` cannot write to them.
  - `enrich` also can't read the runner's environment, which holds the Actions token.
  - After each proof, every `enrich` process is killed, and the workspace and the user's files in `/tmp`, `/var/tmp` and `/dev/shm` are deleted.
- **`collect` job:** it alone holds `contents: write`, and only to upload release assets. It parses artifacts as JSON and never runs them. It accepts only these files:
  - `enrich-batch-<i>/<id>.json` or `<id>.failed.json`, for ids the plan put in batch `i`;
  - `report.json`, of which it keeps only numeric fields.

  It refuses symlinks, oversized files, a record that comes with a failure, and records whose digests don't match
  `content/` at the plan's revision. It recomputes those digests itself.

## Planning, batches and resuming

- **Eligible:** the proof has a valid id, `source.json`, `original.lean`, `statement.lean` and `declarations.json`, and isn't withdrawn.
- **Skipped as done:** the manifest has a record with the same enrichment version, the same proof, statement and declarations digests, and the same upstream snapshot.
- **Given up:** 3 failed attempts on the same proof source. These are excluded until the source changes or the proof is run by hand with `proof_id`.
  Proofs that never ran (cancelled, past the deadline, artifact expired) are *missing*. That isn't a failed attempt, and the next plan picks them up again.
- **Snapshot:** the first collect stores the upstream revision in the manifest, and every later run reuses it, so the whole backfill compiles against one upstream, formal-conjectures and Mathlib.
  The extract job checks that each proof's `original.lean` and `statement.lean` are byte-identical to the upstream snapshot's files. A mismatch is a `source` failure.
- **Cost estimate:** a proof's measured time from earlier runs if there is one. Otherwise: `60 + bytes/400 + 0.5·declarations + 0.05·edges + 0.02·premises` seconds.
  That formula is an uncalibrated guess, to be refitted from the benchmark report.
- **Batches:** greedy longest-first. A proof costing at least an average batch runs alone, and ties break by id.
  At most 256 batches run per run (GitHub's matrix limit); the rest are deferred to the next run.
- **Per proof:** 40 minutes. Per job: 180 minutes, and the runner starts no proof after minute 170, so results always upload.

Re-running is the resume mechanism: each run plans only what is missing, stale or failed under the cap. Running a finished backfill again plans nothing.
Changing one proof's source invalidates only that proof's record.

## Runbook

Dispatch from the Actions tab (**enrich** → Run workflow) or with `gh`. The workflow must be on `main` first.

```bash
# 1. Dry run: plan only, no Lean (snapshot, exclusions, batches, capacity in the run summary)
gh workflow run enrich.yml -f dry_run=true

# 2. Smoke test: 5 proofs across the cost range, one job
gh workflow run enrich.yml -f dry_run=false -f limit=5 -f batch_size=5 -f max_parallel=1

# 3. Benchmark: 100 proofs on up to 5 jobs
gh workflow run enrich.yml -f dry_run=false -f limit=100 -f batch_size=20 -f max_parallel=5

# 4. Full backfill (after reviewing the benchmark); re-run the same command to resume
gh workflow run enrich.yml -f dry_run=false -f batch_size=20 -f max_parallel=18

# One proof, regenerated even if valid
gh workflow run enrich.yml -f dry_run=false -f proof_id=arxiv-1801.06737 -f force=true

# Recovery: the collect job of run 123 failed or was cancelled, but its artifacts (kept 1 day) exist
gh workflow run enrich.yml -f dry_run=false -f collect_run_id=123
```

`max_parallel=18` leaves two of the free plan's 20 concurrent jobs for sync, extract and site.
Successful smoke-test and benchmark records stay in the manifest, so the full run skips them.

Watch and inspect:

```bash
gh run list --workflow enrich.yml
gh run watch <run-id>
gh release download enrichment-v0.1.0 --pattern manifest.json --pattern 'report-*.json' --dir enrichment-data
```

Download and verify everything:

```bash
gh release download enrichment-v0.1.0 --dir enrichment-data
python3 -I research/enrichment/verify_download.py enrichment-data
```

**Recovery cases**
- **Cancelled run:** `collect` still runs (`if: always()`) on whatever artifacts exist. Then dispatch again to finish.
- **`collect` failed or was cancelled:** dispatch with `collect_run_id` within a day, or just dispatch again. Expired artifacts only cost a re-run of those proofs.
- **Interrupted upload:** the manifest is uploaded last, so an interrupted upload leaves the old manifest in place.
  Orphan shards from the failed upload aren't referenced, and the next collect replaces or ignores them.
- **Start a new snapshot or version:** bump `ENRICHMENT_VERSION` in `enrich_lib.py`, which also changes the release tag.

## Not covered yet

- The extractor's fixture tests use core Lean only. Running it against Mathlib through the workflow is what the smoke test checks.
- These have never run on GitHub: the sandbox (sudo user, read-only template, Lake behaviour with read-only Mathlib packages), the setup time, and the real cost model. The smoke test and benchmark cover them.
- Checking and extraction are two Lean passes per proof: upstream's `check.sh` and then `Enrich.lean`. Combining them into one would roughly halve proof time, but it needs proof that the checker's verdict and axiom audit are unchanged, so it isn't done.
