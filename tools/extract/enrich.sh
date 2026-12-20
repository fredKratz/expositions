#!/usr/bin/env bash
# Usage: OMA_FC=<formal-conjectures checkout> tools/extract/enrich.sh <upstream_checkout> <proof_id> [<declarations.json>]
# Prints one enrichment JSON object on stdout (format: tools/extract/ENRICH.md). Same checks and exit
# codes as extract.sh: 2 if upstream tools/check.sh does not accept the proof, 3 if OMA_FC is not at the
# commit upstream pins. With a declarations.json, its digest is recorded as declarationsSha.
# Optional env: EXTRACTOR_REVISION (else this checkout's HEAD); ENRICH_TIMES_FILE gets "check=<s> extract=<s>".
set -euo pipefail
[ $# -ge 2 ] && [ $# -le 3 ] || { echo "usage: enrich.sh <upstream_checkout> <proof_id> [<declarations.json>]" >&2; exit 64; }
UP="$(cd "$1" && pwd)"; ID="$2"; DECL="${3:-}"
HERE="$(cd "$(dirname "$0")" && pwd)"
[[ "$ID" =~ ^[A-Za-z0-9._-]+$ ]] && [[ "$ID" != .* ]] || { echo "bad proof id: $ID" >&2; exit 64; }
: "${OMA_FC:?set OMA_FC to the formal-conjectures checkout (see upstream VERIFY.md)}"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
sha() { if command -v sha256sum >/dev/null; then sha256sum | cut -d' ' -f1; else shasum -a 256 | cut -d' ' -f1; fi; }

PIN="$(jq -r '.meta.upstreamCommit // empty' "$UP/data/catalog.json" 2>/dev/null || true)"
HAVE="$(git -C "$OMA_FC" rev-parse HEAD 2>/dev/null || true)"
if [ -z "$PIN" ] || [ "$HAVE" != "$PIN" ]; then
  echo "formal-conjectures at $OMA_FC is at ${HAVE:-unknown}, but upstream pins ${PIN:-nothing}." >&2
  exit 3
fi

T0=$SECONDS
(cd "$UP" && OMA_FC="$OMA_FC" tools/check.sh "proofs/$ID.lean" "$TMP/verdict.json") >&2 || true
VERDICT="$(jq -r '.verdict // empty' "$TMP/verdict.json" 2>/dev/null || true)"
[ "$VERDICT" = accepted ] || { echo "check.sh verdict: ${VERDICT:-none}; not enriching" >&2; exit 2; }

T1=$SECONDS
cat "$UP/proofs/$ID.lean" "$HERE/Enrich.lean" > "$TMP/Sub.lean"
MSGS="$(cd "$OMA_FC" && lake env lean --json "$TMP/Sub.lean")" || { echo "$MSGS" >&2; echo "lean failed" >&2; exit 1; }
OUT="$(printf '%s\n' "$MSGS" | jq -r 'select(.data | startswith("EXPOSITIONS_ENRICH ")) | .data | ltrimstr("EXPOSITIONS_ENRICH ")')"
[ "$(printf '%s\n' "$OUT" | grep -c .)" = 1 ] || { echo "expected exactly one EXPOSITIONS_ENRICH message" >&2; exit 1; }

[ -z "${ENRICH_TIMES_FILE:-}" ] || echo "check=$((T1 - T0)) extract=$((SECONDS - T1))" > "$ENRICH_TIMES_FILE"
DSHA=""; [ -n "$DECL" ] && DSHA="$(jq -cjS . "$DECL" | sha)"
STMT="$UP/statements/$ID.lean"; SSHA=""; [ -f "$STMT" ] && SSHA="$(sha < "$STMT")"
printf '%s' "$OUT" | jq -S \
  --arg id "$ID" --arg dsha "$DSHA" --arg ssha "$SSHA" \
  --arg psha "$(sha < "$UP/proofs/$ID.lean")" \
  --arg lean "$(cat "$OMA_FC/lean-toolchain" 2>/dev/null | tr -d '[:space:]')" \
  --arg mathlib "$(jq -r '[.packages[] | select(.name == "mathlib") | .rev][0] // empty' "$OMA_FC/lake-manifest.json" 2>/dev/null || true)" \
  --arg fc "$HAVE" --arg up "$(git -C "$UP" rev-parse HEAD 2>/dev/null || true)" \
  --arg ex "${EXTRACTOR_REVISION:-$(git -C "$HERE" rev-parse HEAD 2>/dev/null || true)}" \
  '{proofId: $id, enrichmentVersion: "0.1.0", proofSha: $psha,
    declarationsSha: (if $dsha == "" then null else $dsha end), statementSha: (if $ssha == "" then null else $ssha end),
    leanVersion: $lean, mathlibRevision: $mathlib, formalConjecturesRevision: $fc, upstreamRevision: $up,
    extractorRevision: $ex} + .'
