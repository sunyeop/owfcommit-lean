import OwfCommit
import Lean

/-!
# Axiom reachability for each named declaration

Run from the Lean project directory after building the library. Read the
roots from `checks/Axioms.lean`. Walk the kernel declarations directly,
then propagate each allowed axiom backwards along the edges. In particular,
the result on a cycle does not depend on the first node visited. The code
uses no stored axiom summaries. It writes one row per root in
`.lake/axiom-closure.tsv` in the same order as the input.

This is a syntactic reachability test. It can include references in types,
hidden implementations and recursor rules. It makes no minimality claim.
The separate library audit also checks every copy of repeated declarations.
-/

open Lean
namespace AxiomClosure

private def usedBy (c : ConstantInfo) : Array Name := Id.run do
  let mut deps := c.type.getUsedConstants
  if let some e := c.value? (allowOpaque := true) then
    deps := deps ++ e.getUsedConstants
  match c with
  | .inductInfo i => deps := deps ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo i => deps := deps.push i.induct
  | .recInfo i =>
    deps := deps ++ i.all.toArray
    for rule in i.rules do
      deps := (deps.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return deps

private def queries (file : System.FilePath) : IO (Array Name) := do
  let mut roots := #[]
  let mut seen : Std.HashSet Name := {}
  for row in (← IO.FS.readFile file).splitOn "\n" do
    let cmd := row.trimAscii.toString
    if cmd.isEmpty || cmd.startsWith "--" || cmd == "import OwfCommit" then continue
    if cmd.startsWith "/-" && cmd.endsWith "-/" then continue
    let ["#print", "axioms", key] := cmd.splitOn " " |
      throw <| IO.userError s!"Unexpected query {cmd}"
    let n := key.toName
    if n.isAnonymous || seen.contains n then
      throw <| IO.userError s!"Invalid or repeated query {key}"
    roots := roots.push n
    seen := seen.insert n
  if roots.isEmpty then throw <| IO.userError "Empty set of queries"
  return roots

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.isModule then throwError "Full private imports are required"
  let kernel := env.checked.get
  let dir ← IO.currentDir
  let roots ← queries (dir / "checks" / "Axioms.lean")
  let allowed := #[``Classical.choice, ``Quot.sound, ``propext]
  let mut parents : Std.HashMap Name (List Name) := {}
  let mut seen : Std.HashSet Name := {}
  let mut pending := roots
  for n in roots do seen := seen.insert n
  let mut head := 0
  while head < pending.size do
    let n := pending[head]!
    head := head + 1
    let some c := kernel.find? n | throwError "Missing declaration {n}"
    if c.isUnsafe || c.isPartial then throwError "Nonlogical dependency {n}"
    if c.isAxiom && !allowed.contains n then throwError "Unexpected axiom {n}"
    for dep in usedBy c do
      let previous := parents[dep]?.getD []
      parents := parents.insert dep (n :: previous)
      if seen.contains dep then continue
      seen := seen.insert dep
      pending := pending.push dep

  let mut results : Array (Std.HashSet Name) := #[]
  for ax in allowed do
    let some c := kernel.find? ax | throwError "Unknown axiom {ax}"
    unless c.isAxiom do throwError "Expected an axiom {ax}"
    let mut users : Std.HashSet Name := {ax}
    let mut todo := #[ax]
    let mut position := 0
    while position < todo.size do
      let dep := todo[position]!
      position := position + 1
      for n in parents[dep]?.getD [] do
        if users.contains n then continue
        users := users.insert n
        todo := todo.push n
    results := results.push users
    let count := (roots.filter users.contains).size
    logInfo m!"{count} queries reach {ax}"

  let mut rows : Array String := #[]
  for n in roots do
    let mut fields := #[toString n]
    for ax in allowed, users in results do
      if users.contains n then fields := fields.push (toString ax)
    rows := rows.push (String.intercalate "\t" fields.toList)
  IO.FS.writeFile (dir / ".lake" / "axiom-closure.tsv") (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Checked {roots.size} named roots through {seen.size} kernel declarations."

end AxiomClosure
