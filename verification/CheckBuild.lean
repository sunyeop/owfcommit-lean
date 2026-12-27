import Lean
import Lake.Build.Trace

/-!
Check a normal Lake build of the local project against the *files* on disk.
Read all source files and every local binary, ignoring saved hash shortcuts.
Run from lean/ after the build. This checks consistency with the Lake traces,
separately from the manifest SHA-256 and the Lean kernel replay.
-/

open Lean System

private def verifyArtifact (file : FilePath) (ext expected : String) : IO Unit := do
  let actual := (← Lake.computeBinFileHash file).hex
  unless actual ++ "." ++ ext == expected do
    throw <| IO.userError s!"Lake output mismatch for {file}"
  let side := (← IO.FS.readFile (file.addExtension "hash")).trimAscii.toString
  unless actual == side do
    throw <| IO.userError s!"Lake hash file mismatch for {file}"

private def verifyModule (dir : FilePath) (name : Name) : IO Nat := do
  let stem : FilePath := name.components.foldl (fun path p => path / p.toString) (FilePath.mk ".")
  let sourceFile := dir / stem.addExtension "lean"
  let stem := stem.toString
  let lib := dir / ".lake" / "build" / "lib" / "lean"
  let ir := dir / ".lake" / "build" / "ir"
  let j ← IO.ofExcept <| Json.parse (← IO.FS.readFile (lib / (stem ++ ".trace")))
  let synthetic ← IO.ofExcept <| (j.getObjVal? "synthetic").bind Json.getBool?
  if synthetic then throw <| IO.userError s!"Synthetic trace for {stem}"
  let inputs ← IO.ofExcept <| (j.getObjVal? "inputs").bind Json.getArr?
  let source := (← Lake.computeTextFileHash sourceFile).hex
  let mut matchesSource := 0
  for row in inputs do
    let key ← IO.ofExcept <| (row.getArrVal? 0).bind Json.getStr?
    if key.endsWith ".lean" then
      let expected ← IO.ofExcept <| (row.getArrVal? 1).bind Json.getStr?
      unless (← IO.FS.realPath key) == (← IO.FS.realPath sourceFile) && expected == source do
        throw <| IO.userError s!"Input mismatch for {sourceFile}"
      matchesSource := matchesSource + 1
  unless matchesSource == 1 do throw <| IO.userError s!"Expected one source for {stem}"
  let out ← IO.ofExcept <| j.getObjVal? "outputs"
  let isModule ← IO.ofExcept <| (out.getObjVal? "m").bind Json.getBool?
  let objs ← IO.ofExcept <| (out.getObjVal? "o").bind Json.getArr?
  let exts := if isModule then #["olean","olean.server","olean.private"] else #["olean"]
  unless objs.size == exts.size do throw <| IO.userError s!"Unexpected olean count for {stem}"
  for ext in exts, obj in objs do
    verifyArtifact (lib / (stem ++ "." ++ ext)) ext (← IO.ofExcept obj.getStr?)
  let base := #[("i", lib, "ilean"), ("c", ir, "c")]
  let rest := if isModule then base ++ #[("r", lib, "ir"), ("rs", lib, "ir.sig")] else base
  let fields ← IO.ofExcept out.getObj?
  unless fields.size == 2 + rest.size do throw <| IO.userError s!"Unexpected outputs for {stem}"
  for (key, folder, ext) in rest do
    let expected ← IO.ofExcept <| (out.getObjVal? key).bind Json.getStr?
    verifyArtifact (folder / (stem ++ "." ++ ext)) ext expected
  return exts.size + rest.size

def main : IO Unit := do
  let dir ← IO.currentDir
  unless ← (dir / "OwfCommit.lean").pathExists do throw <| IO.userError "Run from lean/"
  let roots ← IO.mkRef #[`OwfCommit]
  forEachModuleInDir (dir / "OwfCommit") fun name =>
    roots.modify (·.push (`OwfCommit ++ name))
  let modules := (← roots.get).qsort Name.lt
  let mut artifacts := 0
  for name in modules do
    artifacts := artifacts + (← verifyModule dir name)
  IO.println s!"Lake input and output hashes match for {modules.size} modules and {artifacts} artifacts."
