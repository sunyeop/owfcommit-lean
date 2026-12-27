import OwfCommit

/-!
Export source locations for the local declaration names used in the
proof map. Use Lean's ranges, including the position of the name.
A generated declaration may have no range, or share its source range.
-/
open Lean

namespace PaperMap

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
  let out ← IO.FS.Handle.mk (dir / ".lake" / "paper-ranges.jsonl") .write
  let modules ← sourceModules dir
  let mut count : Nat := 0
  for modName in modules do
    let stem := toString modName
    let some idx := env.getModuleIdx? modName | throwError "Missing module {stem}"
    for c in env.header.moduleData[idx]!.constants do
      if c.name.isInternal then continue
      let some loc ← findDeclarationRangesCore? c.name | continue
      unless env.getModuleIdxFor? c.name == some idx do continue
      let r := loc.selectionRange
      let row := Json.arr #[toJson stem, toJson (toString c.name), toJson c.isTheorem,
        toJson r.pos.line, toJson r.pos.column, toJson r.endPos.column,
        toJson loc.range.pos.line, toJson loc.range.endPos.line]
      out.putStrLn row.compress
      count := count + 1
  out.flush
  logInfo m!"Exported {count} declaration ranges for {modules.size} modules"

end PaperMap
