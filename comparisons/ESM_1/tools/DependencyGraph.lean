import Lean
import Catalogue
import MovingDepth
open Lean
/-! Export the graph retained by the kernel, including generated constants.
Do not export external dependencies or source bodies. -/
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let own : Array Name := #[`Calculus, `Combinators, `Lamps, `Emulation, `Census, `Signals, `Transversals, `Constraints, `Mergers, `Decisions, `Graphs, `Trees, `Interaction, `Traces, `Returns, `Experiments, `Sixteen, `Extension, `LampsNaming, `Comparisons, `Language, `ColorTypes, `Naming, `MovingDepth, `Order, `Catalogue]
  let origin := fun (n : Name) => do
    let i ← env.getModuleIdxFor? n
    env.header.moduleNames[i.toNat]?
  let internal := fun (n : Name) => (origin n).any (fun m => own.contains m)
  let handle ← IO.FS.Handle.mk "dependencies.jsonl" IO.FS.Mode.write
  let mut total : Nat := 0
  for (n, c) in env.constants.toList do
    let some m := origin n | continue
    unless own.contains m do continue
    let kind := match c with
      | .thmInfo _ => "theorem" | .defnInfo _ => "def"
      | .axiomInfo _ => "axiom" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    let values := match c with
      | .thmInfo v => v.value.getUsedConstants
      | .defnInfo v => v.value.getUsedConstants
      | .opaqueInfo v => v.value.getUsedConstants
      | _ => #[]
    let deps := (values ++ c.type.getUsedConstants).filter internal
    let pos ← findDeclarationRanges? n
    let row := Json.mkObj [
      ("name",toJson n.toString), ("module",toJson m.toString), ("kind",toJson kind),
      ("line",toJson ((pos.map fun a => a.range.pos.line).getD 0)),
      ("deps",toJson (deps.map (·.toString)))]
    handle.putStrLn row.compress
    total := total+1
  handle.flush
  logInfo m!"Recorded {total} local declarations."

