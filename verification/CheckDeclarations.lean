import Lean
open Lean

/-!
Compare the logical declarations of two Lean builds. Pass two library
directories and the relative .olean paths to compare. For a file compiled
with the module system, both directories must also contain its .olean.server
and .olean.private parts. The three parts share data and are read in order.

This checks imports, declaration indices, types, proof and definition bodies,
opaque implementations and recursor rules in every part. In a type, outer
universal binders may differ in macro scopes if the underlying names agree.
The check excludes serialization layout, environment extension payloads and IR.
-/
namespace ObjectCheck

deriving instance BEq for QuotKind, QuotVal, InductiveVal, ConstantInfo

def sameBody (a b : ConstantInfo) : Bool :=
  match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
  | none, none => true
  | some x, some y => x.equal y
  | _, _ => false

def sameRules (a b : ConstantInfo) : Bool :=
  match a, b with
  | .recInfo x, .recInfo y =>
    x.rules.length == y.rules.length &&
    (x.rules.zip y.rules).all (fun (r, s) => r.rhs.equal s.rhs)
  | .recInfo _, _ | _, .recInfo _ => false
  | _, _ => true

/-- Compare the outer universal binders without dropping source names,
binder annotations, domains or any expression inside the conclusion. -/
def scopeChanges (x y : Expr) : Option Nat :=
  if x.equal y then some 0 else
    match x, y with
    | .forallE a t b i, .forallE c u d j => do
      guard (i == j && t.equal u)
      guard (a == c || (a.hasMacroScopes && c.hasMacroScopes &&
        a.eraseMacroScopes == c.eraseMacroScopes))
      let n ← scopeChanges b d
      return if a == c then n else n + 1
    | _, _ => none
termination_by structural x

def compareNames (kind : String) (a b : Array Name) : IO Unit := do
  if a == b then return
  for i in [:max a.size b.size] do
    unless a[i]? == b[i]? do
      let left := (a[i]?.map toString).getD "<absent>"
      let right := (b[i]?.map toString).getD "<absent>"
      throw <| IO.userError s!"{kind} index mismatch at {i}, left={left}, right={right}"

def describe (e : Expr) : String :=
  match e with
  | .app .. => "application"
  | .lam .. => "lambda"
  | .forallE .. => "universal quantifier"
  | .letE .. => "let binding"
  | .proj n i _ => s!"projection {n}.{i}"
  | .mdata .. => "metadata"
  | _ => toString e

/-- Show the first differing subterm without printing a whole proof. -/
def firstDifference (x y : Expr) : String :=
  match x, y with
  | .app f a, .app g b =>
    if f.equal g then firstDifference a b else firstDifference f g
  | .lam n t a i, .lam m u b j | .forallE n t a i, .forallE m u b j =>
    if n != m || i != j then s!"binders {n} ({repr i}) and {m} ({repr j})"
    else if t.equal u then firstDifference a b else firstDifference t u
  | .letE n t v a i, .letE m u w b j =>
    if n != m || i != j then s!"let binders {n} (nondep={i}) and {m} (nondep={j})"
    else if !t.equal u then firstDifference t u
    else if !v.equal w then firstDifference v w
    else firstDifference a b
  | .proj n i a, .proj m j b =>
    if n == m && i == j then firstDifference a b else s!"projections {n}.{i} and {m}.{j}"
  | .mdata _ a, .mdata _ b =>
    if a.equal b then "metadata" else firstDifference a b
  | _, _ => s!"left={describe x}, right={describe y}"
termination_by structural x

def compareData (a b : ModuleData) : IO Unit := do
  unless a.isModule == b.isModule do throw <| IO.userError "Module format mismatch"
  unless a.imports == b.imports do
    compareNames "Import" (a.imports.map (·.module)) (b.imports.map (·.module))
    throw <| IO.userError "Import modifiers differ"
  compareNames "Declaration" a.constNames b.constNames
  compareNames "Extra declaration" a.extraConstNames b.extraConstNames
  IO.println s!"entries={a.constants.size}/{b.constants.size}, names in same order={a.constNames == b.constNames}, extra names equal={a.extraConstNames == b.extraConstNames}"
  let mut byName : Std.HashMap Name ConstantInfo := {}
  for c in b.constants do
    if byName.contains c.name then throw <| IO.userError s!"Duplicate {c.name}"
    byName := byName.insert c.name c
  let mut renamed := 0
  let mut diffs := 0
  let mut proofs := 0
  for c in a.constants do
    let some e := byName[c.name]? | throw <| IO.userError s!"Absent {c.name}"
    byName := byName.erase c.name
    if c.isTheorem then proofs := proofs + 1
    let changes := scopeChanges c.type e.type
    if let some n := changes then
      if n > 0 then
        IO.println s!"Generated binder scopes differ in {c.name} ({n})"
        renamed := renamed + n
    let body := sameBody c e
    let rules := sameRules c e
    unless c == e && changes.isSome && body && rules do
      diffs := diffs + 1
      IO.println s!"Different {c.name}, entry={c == e}, type={c.type.equal e.type}, body={body}, rules={rules}"
      if changes.isNone then IO.println s!"Type of {c.name} differs, {firstDifference c.type e.type}"
      if !body then
        match c.value? true, e.value? true with
        | some x, some y => IO.println s!"Body of {c.name} differs, {firstDifference x y}"
        | _, _ => IO.println s!"Only one side has a body for {c.name}"
      if let .recInfo x := c then
        if let .recInfo y := e then
          for r in x.rules, s in y.rules do
            unless r.rhs.equal s.rhs do
              IO.println s!"Recursor rule for {r.ctor} differs, {firstDifference r.rhs s.rhs}"
  unless byName.isEmpty && diffs == 0 do
    throw <| IO.userError s!"Extra {byName.size}, different {diffs}"
  IO.println s!"Declarations checked {a.constants.size}, theorems {proofs}, differing binder scopes {renamed}. All bodies and recursor rules match exactly."

/-- The base header determines the format even when both companion files
are missing. Only a base file can safely be read on its own. -/
def readParts (base : System.FilePath) : IO (Array (ModuleData × CompactedRegion)) := do
  unless ← base.pathExists do throw <| IO.userError s!"Missing base file {base}"
  let first ← readModuleData base
  let server := OLeanLevel.adjustFileName base .server
  let priv := OLeanLevel.adjustFileName base .private
  for part in [server, priv] do
    let present ← part.pathExists
    if first.1.isModule && !present then
      throw <| IO.userError s!"Incomplete split module {base}, missing {part}"
    if !first.1.isModule && present then
      throw <| IO.userError s!"Unexpected companion {part} for single-file module {base}"
  if !first.1.isModule then return #[first]
  -- This API reads the base again to supply its compacted region to both later parts.
  let parts ← readModuleDataParts #[base, server, priv]
  unless parts.size == 3 && parts.all (·.1.isModule) do
    throw <| IO.userError s!"Invalid split module data for {base}"
  return parts

def compareFiles (left right : System.FilePath) (name : String) : IO Unit := do
  unless name.endsWith ".olean" do
    throw <| IO.userError s!"Expected the base .olean file name, got {name}"
  IO.println s!"Checking {name}"
  let a ← readParts (left / name)
  let b ← readParts (right / name)
  unless a.size == b.size do
    throw <| IO.userError s!"Module format mismatch for {name}, left={a.size} parts, right={b.size} parts"
  for (x, _) in a, (y, _) in b, suffix in ["", ".server", ".private"] do
    let part := name ++ suffix
    if a.size > 1 then IO.println s!"Comparing part {part}"
    try
      compareNames "Left constant" x.constNames (x.constants.map (·.name))
      compareNames "Right constant" y.constNames (y.constants.map (·.name))
      compareData x y
    catch e =>
      throw <| IO.userError s!"{part} failed, {e}"

end ObjectCheck

def main (args : List String) : IO Unit := do
  let left :: right :: names := args | throw <| IO.userError "Expected two library folders, followed by file names"
  if names.isEmpty then throw <| IO.userError "Expected at least one module file name"
  for n in names do ObjectCheck.compareFiles left right n
