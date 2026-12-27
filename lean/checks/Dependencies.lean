import OwfCommit
import Lean

/-!
Audit the kernel declarations of every Lean source at the project root or
under OwfCommit/, including private names, generated declarations and
structures. The imports must cover every source. A declaration can belong
to a module even when its name has a different namespace.

Both worklists share a visited map. Each local module entry is checked
even when Lean has coalesced multiple entries with the same name. The map also
records a dependency path for diagnostics. This checks the imported kernel data.
Run a clean build first to ensure these data correspond to the source files.
-/

open Lean

namespace DependencyAudit

private def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Use Lean's module traversal for the library directory only. Each
subdirectory contributes a component, so files with the same basename in
different directories are checked independently. -/
private def projectModules (root : System.FilePath) : IO (Array Name) := do
  let names ← IO.mkRef (#[] : Array Name)
  for entry in ← root.readDir do
    if entry.path.extension != some "lean" then continue
    let some stem := entry.path.fileStem | continue
    names.modify (·.push (Name.mkSimple stem))
  let library := root / "OwfCommit"
  if ← library.pathExists then
    forEachModuleInDir library fun name =>
      names.modify (·.push (`OwfCommit ++ name))
  return (← names.get).qsort Name.lt

/-- Traverse every type and every body, including opaque terms, projection references,
mutual inductives and the right hand sides of recursor rules. -/
private def dependencies (c : ConstantInfo) : Array Name := Id.run do
  let mut refs := c.type.getUsedConstants
  if let some body := c.value? (allowOpaque := true) then
    refs := refs ++ body.getUsedConstants
  match c with
  | .inductInfo v => refs := refs ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => refs := refs.push v.induct
  | .recInfo v =>
    refs := refs ++ v.all.toArray
    for rule in v.rules do
      refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return refs

/-- Reconstruct the first dependency path to a rejected declaration. -/
private def path (seen : Std.HashMap Name Name) (target : Name) : String := Id.run do
  let mut current := target
  let mut chain := [toString current]
  for _ in [:seen.size] do
    let some parent := seen[current]? | break
    if parent.isAnonymous then break
    chain := toString parent :: chain
    current := parent
  return String.intercalate " → " chain

/-- Lean generates a partial executable copy for recursive definitions. A matching
name alone is insufficient. Require a safe definition of the very same type in the
same module. These copies are checked separately after the logical graph, so no
logical declaration may depend on one. -/
private def compilerCopy (env : Environment) (c : ConstantInfo) : Bool := Id.run do
  let some orig := Compiler.isUnsafeRecName? c.name | return false
  let some info := env.checked.get.find? orig | return false
  let some idx := env.getModuleIdxFor? c.name | return false
  return c.isPartial && info.isDefinition && !info.isPartial && !info.isUnsafe &&
    env.getModuleIdxFor? orig == some idx && c.levelParams == info.levelParams && c.type == info.type

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  if env.header.isModule then throwError "The audit requires full private imports"
  let kernel := env.checked.get
  let source ← IO.FS.realPath (← getFileName)
  let some root := source.parent.bind (·.parent) | throwError "Missing project directory"
  unless ← (root / "lakefile.toml").pathExists do throwError "Missing Lean project at {root}"
  -- Start with the module tables to retain private and generated declarations.
  let mut logical : Array ConstantInfo := #[]
  let mut copies : Array ConstantInfo := #[]
  let mut modules : Nat := 0
  let mut privates : Nat := 0
  let mut structures : Nat := 0
  let mut omitted : Array Name := #[]
  for name in ← projectModules root do
    let some idx := env.getModuleIdx? name | do
      omitted := omitted.push name
      continue
    let imported := env.header.modules[idx]!
    unless imported.hasData && imported.importAll do
      throwError "Missing module data for {name}"
    modules := modules + 1
    for c in env.header.moduleData[idx]!.constants do
      if (kernel.find? c.name).isNone then
        throwError "Missing kernel declaration {c.name} in {name}"
      if c.isAxiom then throwError "Project axiom {c.name} in {name}"
      if isExtern env c.name || (Compiler.getImplementedBy? env c.name).isSome then
        throwError "External implementation for {c.name} in {name}"
      if isPrivateName c.name then privates := privates + 1
      if c.isInductive && isStructure env c.name then structures := structures + 1
      if c.isPartial then copies := copies.push c else logical := logical.push c
  if logical.isEmpty then throwError "No project declarations imported"
  if !omitted.isEmpty then
    throwError "{omitted.size} local modules missing from the imports, including {omitted.take 8}"
  -- Breadth-first search. A root has the anonymous parent. Any other entry records
  -- the first edge that reached it, including edges across module boundaries.
  let mut seen : Std.HashMap Name Name := {}
  let mut axioms : Array Name := #[]
  let mut roots : Nat := 0
  for executable in [false, true] do
    let mut todo := if executable then copies else logical
    for c in todo do
      if seen.contains c.name then continue
      seen := seen.insert c.name .anonymous
      roots := roots + 1
    let mut head : Nat := 0
    while head < todo.size do
      let c := todo[head]!
      head := head + 1
      if c.isUnsafe then
        throwError "Unsafe declaration at {path seen c.name}"
      if c.isPartial && !(executable && compilerCopy env c) then
        throwError "Untrusted partial declaration at {path seen c.name}"
      if c.isAxiom then
        unless allowed.contains c.name do
          throwError "Forbidden axiom at {path seen c.name}"
        axioms := axioms.push c.name
      for ref in dependencies c do
        if seen.contains ref then continue
        seen := seen.insert ref c.name
        let some next := kernel.find? ref |
          throwError "Unresolved reference at {path seen ref}"
        todo := todo.push next
  logInfo <| m!"Verified {roots} distinct declarations in {modules} project modules. " ++
    m!"Scanned {logical.size + copies.size} entries, including {privates} private and " ++
    m!"{structures} structure entries. Checked {copies.size} compiler copies separately. " ++
    m!"Visited {seen.size} distinct constants. Axioms {axioms}."

end DependencyAudit
