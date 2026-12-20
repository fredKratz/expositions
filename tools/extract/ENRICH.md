# Enrichment output (v0.1.0)

`Enrich.lean` is appended to a proof file in place of `Dump.lean` (`enrich.sh` does this after the same
pin check and upstream `check.sh` as `extract.sh`). It does not change `declarations.json` or the
production extractor. It records which constants each declaration uses **in its statement** (elaborated
type) and **in its proof or definition** (elaborated value), so the declarations can later be linked to
concepts in the SciLib Mathlib RDF graph.

## Top level

| field | meaning |
|---|---|
| `proofId`, `enrichmentVersion` | proof and format version |
| `proofSha`, `statementSha` | SHA-256 of the upstream proof and statement files used |
| `declarationsSha` | `jq -cjS . declarations.json \| sha256sum`, the digest structures pin (null if not given) |
| `leanVersion`, `mathlibRevision`, `formalConjecturesRevision`, `upstreamRevision`, `extractorRevision` | the pins the run used |
| `root` | `OMA.solution` or `OMA.disproof`, as in `declarations.json` |
| `modules` | sorted `[{name, origin}]`; `origin` from the module's first component: `OMAStatements` → `statement`, `FormalConjectures*` → `formalConjectures`, `Mathlib` → `mathlib`, `Init`/`Std`/`Lean`/`Lake` → `leanCore`, anything else → `dependency` |
| `externals` | every imported constant named in the file → index into `modules` (null: origin unknown) |
| `generatedExternals` | the externals that are compiler/elaborator helpers by Dump.lean's rules (`rec`, `casesOn`, `match_N`, …) |
| `premises` | Dump.lean's proof-wide premise set, re-derived (for reconciliation) |
| `nodes` | one per `declarations.json` node, same ids and order |

## Nodes

| field | meaning |
|---|---|
| `id`, `kind` | as in `declarations.json` (fully qualified user-facing name; private names without their `_private` prefix) |
| `leanKind` | `theorem`, `def`, `opaque`, `axiom`, `inductive`, `constructor`, `recursor` or `quot` |
| `namespace`, `private` | the name's prefix; whether it was declared `private` |
| `usesInType` | `{internal, external, viaHelper}` for the elaborated type |
| `usesInValue` | the same for the value; **null when the declaration has no value** (axioms, inductives, constructors), and `{internal: [], external: [], viaHelper: []}` when it has a value that references nothing |
| `hasValue` | whether a value exists |
| `constructors` | an inductive's constructors (only on inductives) |
| `typeSize`, `valueSize` | distinct subterms of the expression (shared subterms counted once, metadata nodes included); `valueSize` null without a value |
| `sourceRange` | `{startLine, endLine}` in the proof file, null if Lean recorded none |
| `deps` | Dump.lean's deps, re-derived (for reconciliation) |

`internal` lists other nodes of this proof, and `external` lists imported constants. Both use the same
helper rule as Dump.lean: generated helpers (`match_N`, `proof_N`, `eq_N`, `splitter`, …) are never listed but are looked through,
and so are constants Lean added to this file on demand. `viaHelper` is the subset reached only
through such a helper, not named directly in the expression. A constant may appear in both
`usesInType` and `usesInValue`. A node's own name is never listed. Every list is sorted and
deduplicated; reference counts are the list lengths.

## Invariants (checked by `test-enrich.sh`)

- `nodes[].id`, `deps`, `root` and `premises` equal Dump.lean's output for the same file.
- `deps` = sorted union of `usesInType.internal`, `usesInValue.internal` and the constructors that are nodes.
- `premises` = sorted union of all nodes' `usesInType.external` and `usesInValue.external`.
- Output is byte-identical across runs.

Not recorded: statement text (already in `declarations.json`), tactic traces, proof states, RDF resolution.
