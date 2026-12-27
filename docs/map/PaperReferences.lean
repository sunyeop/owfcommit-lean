import OwfCommit

/-!
Export project-to-project declaration references for the manuscript map.
Run from the Lean project root. Report paths include both type and body
edges. A reference in a theorem's type alone need not be a proof step.
The separate checks/Dependencies.lean traverses external references too.
-/
open Lean

namespace PaperMap

private def bodyRefs (c : ConstantInfo) : Array Name := Id.run do
  let mut refs : Array Name := #[]
  if let some body := c.value? (allowOpaque := true) then
    refs := body.getUsedConstants
  match c with
  | .inductInfo v => refs := refs ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => refs := refs.push v.induct
  | .recInfo v =>
    refs := refs ++ v.all.toArray
    for rule in v.rules do
      refs := refs.push rule.ctor ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return refs

/-- List the umbrella and all library sources independently of imports. -/
private def sourceModules (dir : System.FilePath) : IO (Array Name) := do
  let names ← IO.mkRef #[`OwfCommit]
  forEachModuleInDir (dir / "OwfCommit") fun name =>
    names.modify (·.push (`OwfCommit ++ name))
  return (← names.get).qsort Name.lt

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.isModule then throwError "Full imports required"
  let dir ← IO.currentDir
  unless ← (dir / "OwfCommit.lean").pathExists do throwError "Run from lean/"
  let file := dir / ".lake" / "paper-references.jsonl"
  let mut modules : Array (String × ModuleIdx) := #[]
  let mut names : Std.HashSet Name := {}
  for modName in ← sourceModules dir do
    let stem := toString modName
    let some idx := env.getModuleIdx? modName | throwError "Missing module {stem}"
    modules := modules.push (stem, idx)
    for c in env.header.moduleData[idx]!.constants do
      names := names.insert c.name
  let listed := fun (as : Array Name) =>
    ((as.filter fun a => names.contains a).map toString).qsort (· < ·)
  let out ← IO.FS.Handle.mk file .write
  for (s,i) in modules.qsort (fun x y => x.1 < y.1) do
    for c in env.header.moduleData[i]!.constants do
      let row := Json.arr #[toJson s, toJson (toString c.name), toJson c.isTheorem,
        toJson (listed c.type.getUsedConstants), toJson (listed (bodyRefs c))]
      out.putStrLn row.compress
  out.flush
  logInfo m!"Exported {names.size} names in {modules.size} modules"

end PaperMap
