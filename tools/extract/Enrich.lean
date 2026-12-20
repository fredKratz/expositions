
/-! Expositions enrichment (v0.1.0). Appended to a proof file instead of Dump.lean; logs one message
`EXPOSITIONS_ENRICH {...}`. Same nodes and the same helper rules as Dump.lean, but each node's
elaborated type and value are traversed separately, so a reference can be told apart as part of the
statement (`usesInType`) or of the proof/definition (`usesInValue`). It also re-derives Dump.lean's
`deps` and `premises` so the two can be reconciled. See tools/extract/ENRICH.md for the format. -/
open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  -- Constants added by this file (not imported).
  let locals : NameSet := env.constants.map₂.foldl (fun s n _ => s.insert n) {}
  -- Helper rules: identical to Dump.lean.
  let auxSuffix (s : String) : Bool :=
    let num (p : String) := s.startsWith p && (s.drop p.length).all Char.isDigit && s.length > p.length
    num "eq_" || num "proof_" || num "match_" || num "_proof_" ||
      ["eq_def", "eq_unfold", "induct", "splitter", "sizeOf_spec", "inj", "injEq", "brecOn", "below", "ibelow",
       "binductionOn", "recOn", "casesOn", "noConfusion", "noConfusionType", "rec", "ctorIdx"].contains s
  let userName (n : Name) : Name := (privateToUserName? n).getD n
  let auxPath (n : Name) : Bool := n.components.any fun c => match c with | .str _ s => auxSuffix s | _ => false
  let isAux (n : Name) : Bool :=
    (userName n).isInternal || isAuxRecursor env n || isNoConfusion env n || Lean.Meta.isMatcherCore env n ||
      auxPath (userName n)
  let uses (n : Name) : Array Name :=
    match env.find? n with
    | some ci => ci.getUsedConstantsAsSet.toArray
    | none => #[]
  let nodeNames := (locals.toArray.filter (fun n => !isAux n)).qsort (fun a b => toString (userName a) < toString (userName b))
  let nodeSet : NameSet := nodeNames.foldl (·.insert ·) {}
  -- From `seed` (constants that occur directly in an expression of node `n`): the nodes and the
  -- imported constants reached, looking through helpers exactly as Dump.lean's `reach` does, and
  -- which of them were reached only through a helper.
  let reach (n : Name) (seed : Array Name) : NameSet × NameSet × NameSet := Id.run do
    let direct : NameSet := seed.foldl (·.insert ·) {}
    let mut stack := seed
    let mut seen : NameSet := {}
    let mut deps : NameSet := {}
    let mut prem : NameSet := {}
    while !stack.isEmpty do
      let m := stack.back!
      stack := stack.pop
      if seen.contains m || m == n then continue
      seen := seen.insert m
      if nodeSet.contains m then deps := deps.insert m
      else if locals.contains m || (env.getModuleIdxFor? m).isNone then stack := stack ++ uses m
      else prem := prem.insert m
    let via := (deps.toArray ++ prem.toArray).foldl (fun s x => if direct.contains x then s else s.insert x) {}
    return (deps, prem, via)
  let valueOf : ConstantInfo → Option Expr
    | .thmInfo v => some v.value
    | .defnInfo v => some v.value
    | .opaqueInfo v => some v.value
    | _ => none
  let leanKind : ConstantInfo → String
    | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .opaqueInfo _ => "opaque" | .axiomInfo _ => "axiom"
    | .inductInfo _ => "inductive" | .ctorInfo _ => "constructor" | .recInfo _ => "recursor" | .quotInfo _ => "quot"
  -- Distinct subterms (the expression as a DAG, so shared subterms count once). mdata nodes count.
  let dagSize (e : Expr) : Nat := Id.run do
    let mut seen : Std.HashSet Expr := {}
    let mut stack := #[e]
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if seen.contains x then continue
      seen := seen.insert x
      match x with
      | .app f a => stack := (stack.push f).push a
      | .lam _ t b _ => stack := (stack.push t).push b
      | .forallE _ t b _ => stack := (stack.push t).push b
      | .letE _ t v b _ => stack := ((stack.push t).push v).push b
      | .mdata _ b => stack := stack.push b
      | .proj _ _ b => stack := stack.push b
      | _ => pure ()
    return seen.size
  let sortNames (s : NameSet) : Array String := (s.toArray.map (toString ∘ userName)).qsort (· < ·)
  let uses2 (internal external via : NameSet) : Json := Json.mkObj [
    ("internal", toJson (sortNames internal)), ("external", toJson (sortNames external)),
    ("viaHelper", toJson (sortNames via))]
  let mut nodes : Array Json := #[]
  let mut premises : NameSet := {}
  let mut externals : NameSet := {}
  for n in nodeNames do
    let some ci := env.find? n | continue
    -- Dump.lean's combined traversal, for reconciliation with declarations.json.
    let (deps, prem, _) := reach n (uses n)
    premises := prem.foldl (·.insert ·) premises
    let (ti, te, tv) := reach n ci.type.getUsedConstants
    externals := te.foldl (·.insert ·) externals
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "def"
      | _ => "other"
    let (valueFields, ve) : List (String × Json) × NameSet := match valueOf ci with
      | some v =>
        let (vi, ve, vv) := reach n v.getUsedConstants
        ([("usesInValue", uses2 vi ve vv), ("valueSize", toJson (dagSize v))], ve)
      | none => ([("usesInValue", Json.null), ("valueSize", Json.null)], {})
    externals := ve.foldl (·.insert ·) externals
    let ctors : List (String × Json) := match ci with
      | .inductInfo v => [("constructors", toJson ((v.ctors.toArray.map (toString ∘ userName)).qsort (· < ·)))]
      | _ => []
    let range ← match (← findDeclarationRanges? n) with
      | some r => pure (Json.mkObj [("startLine", toJson r.range.pos.line), ("endLine", toJson r.range.endPos.line)])
      | none => pure Json.null
    nodes := nodes.push <| Json.mkObj <| [
      ("id", toJson (toString (userName n))), ("kind", toJson kind), ("leanKind", toJson (leanKind ci)),
      ("namespace", toJson (toString (userName n).getPrefix)), ("private", toJson (isPrivateName n)),
      ("hasValue", toJson (valueOf ci).isSome),
      ("usesInType", uses2 ti te tv), ("typeSize", toJson (dagSize ci.type))] ++ valueFields ++ ctors ++ [
      ("sourceRange", range), ("deps", toJson (sortNames deps))]
  -- Every imported constant named anywhere above, with the module that declares it.
  externals := premises.foldl (·.insert ·) externals
  let modName (m : Name) : Option Name := (env.getModuleIdxFor? m).map fun i => env.header.moduleNames[i.toNat]!
  let origin (mod : Name) : String :=
    match mod.getRoot.toString with
    | "OMAStatements" => "statement"
    | "FormalConjectures" | "FormalConjecturesForMathlib" => "formalConjectures"
    | "Mathlib" => "mathlib"
    | "Init" | "Std" | "Lean" | "Lake" => "leanCore"
    | _ => "dependency"
  let extNames := sortNames externals
  let byUser : Std.HashMap String Name := externals.foldl (fun m x => m.insert (toString (userName x)) x) {}
  let mut mods : Array Name := #[]
  for s in extNames do
    if let some mod := (byUser.get? s).bind modName then
      unless mods.contains mod do mods := mods.push mod
  mods := mods.qsort (fun a b => toString a < toString b)
  let mut modIdx : Std.HashMap Name Nat := {}
  for i in [0:mods.size] do
    modIdx := modIdx.insert mods[i]! i
  let extTable : List (String × Json) := extNames.toList.map fun s =>
    let mi := (byUser.get? s).bind modName |>.bind modIdx.get?
    (s, match mi with | some i => toJson i | none => Json.null)
  let generated := extNames.filter fun s => (byUser.get? s).any isAux
  let root := if env.contains `OMA.solution then "OMA.solution" else "OMA.disproof"
  let out := Json.mkObj [
    ("root", toJson root),
    ("modules", Json.arr (mods.map fun m => Json.mkObj [("name", toJson (toString m)), ("origin", toJson (origin m))])),
    ("externals", Json.mkObj extTable), ("generatedExternals", toJson generated),
    ("nodes", Json.arr nodes), ("premises", toJson (sortNames premises))]
  logInfo m!"EXPOSITIONS_ENRICH {out.compress}"
