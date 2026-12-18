import Lean

/-!
Read the compiled environments independently. Follow the value and type of
each declaration, including the constructors of inductive types. Compare
the dependency closure of the record definition before inspecting any
comparison theorem. No entry is evaluated.
-/

open Lean

/-- Lean may reuse an identical matcher or sparse case eliminator
under a different generated name when several modules are concatenated.
Compare its actual body, including references to the data it inspects.
This function is used only on Lean's well-typed declarations. -/
private def expand (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | k+1, e => e.replace fun t => match t with
    | .mdata _ v => some (expand env k v)
    | .const n levels => do
      let .str _ last := n | none
      let generated (pre : String) :=
        last.startsWith pre && (last.drop pre.length).toString.toNat?.isSome
      guard (generated "match_" || generated "_sparseCasesOn_")
      let .defnInfo d ← env.checked.get.find? n | none
      return expand env k (d.value.instantiateLevelParams d.levelParams levels)
    | _ => none

private def sameKind : ConstantInfo → ConstantInfo → Bool
  | .defnInfo a, .defnInfo b => a.safety == b.safety
  | .thmInfo _, .thmInfo _ => true
  | .opaqueInfo a, .opaqueInfo b => a.isUnsafe == b.isUnsafe
  | .inductInfo a, .inductInfo b =>
    a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.all == b.all && a.ctors == b.ctors && a.numNested == b.numNested &&
    a.isRec == b.isRec && a.isReflexive == b.isReflexive
  | .ctorInfo a, .ctorInfo b =>
    a.induct == b.induct && a.cidx == b.cidx &&
    a.numParams == b.numParams && a.numFields == b.numFields
  | .recInfo a, .recInfo b =>
    let rows (r : RecursorVal) := r.rules.map fun t => (t.ctor,t.nfields)
    a.all == b.all && a.numParams == b.numParams && a.numIndices == b.numIndices &&
    a.numMotives == b.numMotives && a.numMinors == b.numMinors &&
    a.k == b.k && rows a == rows b
  | _, _ => false

private def terms (env : Environment) (c : ConstantInfo) : Array Expr := Id.run do
  let mut a := #[expand env 256 c.type]
  if let some value := c.value? true then a := a.push (expand env 256 value)
  if let .recInfo r := c then
    for row in r.rules do a := a.push (expand env 256 row.rhs)
  return a

private def used (c : ConstantInfo) (es : Array Expr) : NameSet := Id.run do
  let mut names : NameSet := {}
  for e in es do names := names ++ e.getUsedConstantsAsSet
  if let .inductInfo i := c then names := names ++ .ofList i.ctors
  if let .recInfo r := c then
    names := names ++ .ofList r.all
    for row in r.rules do names := names.insert row.ctor
  return names

private def checkRoot (left right : Environment) (root : Name) : IO Unit := do
  let mut pending := #[root]
  let mut seen : NameSet := {}
  let mut own := 0
  let mut shared := 0
  let mut all := 0
  while h : 0 < pending.size do
    let n := pending.back
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    all := all + 1
    let some a := left.checked.get.find? n | throw <| IO.userError s!"missing in first module: {n}"
    let some b := right.checked.get.find? n | throw <| IO.userError s!"missing in second module: {n}"
    let some idx := left.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    let mod := left.header.moduleNames[idx.toNat]!
    let some other := right.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    let fromModule := right.header.moduleNames[other.toNat]!
    if mod.getRoot == `Init then
      unless mod == fromModule do throw <| IO.userError s!"changed origin: {n}"
      continue
    unless mod == `Number106 do throw <| IO.userError s!"unexpected origin: {mod} / {n}"
    if (`Fusion.Dot).isPrefixOf n || (`Fusion.Shape).isPrefixOf n then
      shared := shared + 1
    else
      unless n == `TreeColors.hundredSixthEntry || (`Dovetail).isPrefixOf n do
        throw <| IO.userError s!"unexpected project symbol: {n}"
      own := own + 1
    let as := terms left a
    let bs := terms right b
    unless sameKind a b && a.levelParams == b.levelParams && as == bs do
      throw <| IO.userError s!"different checked terms: {n}"
    let deps := used a as
    let otherDeps := used b bs
    for k in otherDeps do
      unless deps.contains k do throw <| IO.userError s!"extra edge: {n} -> {k}"
    for k in deps do
      unless otherDeps.contains k do throw <| IO.userError s!"missing edge: {n} -> {k}"
      pending := pending.push k
  IO.println s!"{root}: {own} record declarations, {shared} raw type declarations, {all-own-shared} library references"

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let small ← importModules #[{module := `Number106}] {}
  let large ← importModules #[{module := (args.headD "Standalone").toName}] {}
  checkRoot small large `TreeColors.hundredSixthEntry
  checkRoot small large `Dovetail.decode
