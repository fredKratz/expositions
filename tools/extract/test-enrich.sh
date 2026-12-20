#!/usr/bin/env bash
# Fixture test for Enrich.lean: core Lean only, no Mathlib (run like test.sh).
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
FIX="$HERE/fixture"
TMP="$(mktemp -d)"; trap 'rm -rf "$TMP"' EXIT
cp "$FIX/lean-toolchain" "$TMP/lean-toolchain"
fail() { echo "enrich fixture: FAIL ($1)" >&2; exit 1; }
# msg <fixture> <tool> <tag>: the one <tag> message from compiling the fixture with the tool appended.
msg() {
  cat "$FIX/$1" "$HERE/$2" > "$TMP/Sub.lean"
  local out; out="$(cd "$TMP" && lean --json Sub.lean)" || { echo "$out" >&2; fail "lean, $1"; }
  out="$(printf '%s\n' "$out" | jq -r --arg t "$3 " 'select(.data | startswith($t)) | .data | ltrimstr($t)')"
  [ "$(printf '%s\n' "$out" | grep -c .)" = 1 ] || fail "expected one $3 message for $1"
  printf '%s' "$out" | jq -S .
}
has() { jq -e --arg id "$2" ".nodes[] | select(.id == \$id) | $3" <<<"$1" >/dev/null || fail "$2: $3"; }

# Every fixture: Enrich.lean finds Dump.lean's nodes, deps and premises, and type ∪ value
# (plus an inductive's constructors) gives back each node's deps and the proof's premises.
for f in Fixture.lean Split.lean Disproof.lean Enrich.lean Single.lean; do
  E="$(msg "$f" Enrich.lean EXPOSITIONS_ENRICH)"
  G="$(msg "$f" Dump.lean EXPOSITIONS_GRAPH)"
  [ "$(jq -c '[.nodes[] | {id, deps}]' <<<"$E")" = "$(jq -c '[.nodes[] | {id, deps}]' <<<"$G")" ] || fail "$f: nodes or deps differ from Dump.lean"
  [ "$(jq -c '[.root, .premises]' <<<"$E")" = "$(jq -c '[.root, .premises]' <<<"$G")" ] || fail "$f: root or premises differ from Dump.lean"
  jq -e '[.nodes[].id] as $ids | all(.nodes[];
      .deps == ([.usesInType.internal[], (.usesInValue // {}).internal[]?, ((.constructors // [])[] | select(. as $c | $ids | index($c)))] | unique))' <<<"$E" >/dev/null \
    || fail "$f: type and value internals do not reconcile with deps"
  jq -e '.premises == ([.nodes[] | .usesInType.external[], (.usesInValue // {}).external[]?] | unique)' <<<"$E" >/dev/null \
    || fail "$f: type and value externals do not reconcile with premises"
  # Lists are sorted and deduplicated; viaHelper is a subset of what was reached.
  jq -e 'all(.nodes[]; [.usesInType, .usesInValue] | all(.[]; . == null or
      (all(.internal, .external, .viaHelper; . == unique) and ((.viaHelper - .internal - .external) == []))))' <<<"$E" >/dev/null \
    || fail "$f: unsorted lists or a viaHelper name outside the reached sets"
  # Every external has a module in the shared table.
  jq -e '(.modules | length) as $n | ([.nodes[] | .usesInType.external[], (.usesInValue // {}).external[]?] | unique) as $x
      | ($x - (.externals | keys) == []) and all(.externals[]; . != null and . < $n)
      and (.generatedExternals == (.generatedExternals | unique)) and (.generatedExternals - (.externals | keys) == [])' <<<"$E" >/dev/null \
    || fail "$f: externals without a module"
  jq -e 'all(.nodes[]; .sourceRange == null or (.sourceRange.startLine <= .sourceRange.endLine))' <<<"$E" >/dev/null || fail "$f: source range"
  # Deterministic: a second run gives the same bytes.
  [ "$(msg "$f" Enrich.lean EXPOSITIONS_ENRICH)" = "$E" ] || fail "$f: output not deterministic"
done

E="$(msg Enrich.lean Enrich.lean EXPOSITIONS_ENRICH)"
has "$E" Fix.tonly '(.usesInType.internal | index("Fix.P")) and (.usesInValue.internal | index("Fix.P") | not)'
has "$E" Fix.vonly '(.usesInType.internal == []) and (.usesInValue.internal == ["Fix.two_pos'"'"'"])'
has "$E" Fix.both '(.usesInType.internal | index("Fix.P")) and (.usesInValue.internal | index("Fix.P")) and (.usesInValue.internal | index("Fix.tonly"))'
has "$E" Fix.hidden '.private == true and .namespace == "Fix"'
has "$E" Fix.usesHidden '.usesInValue.internal == ["Fix.hidden"]'
has "$E" Fix.ax '.hasValue == false and .usesInValue == null and .valueSize == null and .leanKind == "axiom"'
has "$E" Fix.Color '.hasValue == false and .usesInValue == null and .constructors == ["Fix.Color.blue", "Fix.Color.red"] and .kind == "other"'
has "$E" Fix.sw '(.usesInValue.viaHelper | length > 0) and .typeSize > 0 and .valueSize > 0'
has "$E" Fix.shared '(.usesInValue.internal | index("Fix.ax")) and (.usesInValue.internal | index("Fix.tonly"))'
has "$E" OMA.solution '.sourceRange.startLine == 22 and .usesInValue.internal == ["Fix.shared"]'
jq -e '[.. | strings | select(test("match_|splitter|_private"))] == []' <<<"$E" >/dev/null || fail "helper or private-prefixed names leaked"
jq -e '.modules | all(.[]; .origin == "leanCore")' <<<"$E" >/dev/null || fail "core-only fixture has a non-core module"
S="$(msg Single.lean Enrich.lean EXPOSITIONS_ENRICH)"
jq -e '(.nodes | length) == 1 and .root == "OMA.solution" and .nodes[0].usesInType.internal == [] and .nodes[0].hasValue' <<<"$S" >/dev/null || fail "single declaration"
echo "enrich fixture: ok"
