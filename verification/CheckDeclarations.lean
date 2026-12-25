import Lean
open Lean

/-! Compare the logical declarations of two Lean files. Also check proof
bodies, opaque implementations and the right hand sides of recursor rules
with Expr.equal. In a type, binder names with different macro scopes are
counted separately and allowed only if their name without scopes agrees.
This comparison covers module declarations. It does not compare the
serialization layout or environment extension payloads. -/
namespace ObjectCheck

deriving instance BEq for QuotKind, QuotVal, InductiveVal, ConstantInfo

def sameBody (a b : ConstantInfo) : Bool :=
  match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
  | none, none => true
  | some x, some y => x.equal y
  | _, _ => false

def sameRules (a b : ConstantInfo) : Bool :=
  match a,b with
  | .recInfo x, .recInfo y =>
    x.rules.length == y.rules.length &&
    (x.rules.zip y.rules).all (fun (r,s) => r.rhs.equal s.rhs)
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

def compareData (a b : ModuleData) : IO Unit := do
  unless a.isModule == b.isModule && a.imports == b.imports do
    throw <| IO.userError "Import mismatch"
  unless a.constNames == b.constNames && a.extraConstNames == b.extraConstNames do
    throw <| IO.userError "Declaration index mismatch"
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
    unless c == e && changes.isSome && sameBody c e && sameRules c e do
      diffs := diffs + 1
      IO.println s!"Different {c.name}, entry={c == e}, type={c.type.equal e.type}, body={sameBody c e}, rules={sameRules c e}"
  unless byName.isEmpty && diffs == 0 do
    throw <| IO.userError s!"Extra {byName.size}, different {diffs}"
  IO.println s!"Declarations checked {a.constants.size}, theorems {proofs}, differing binder scopes {renamed}. All bodies and recursor rules match exactly."

end ObjectCheck

def main (args : List String) : IO Unit := do
  let left :: right :: names := args | throw <| IO.userError "Expected two library folders, followed by file names"
  if names.isEmpty then throw <| IO.userError "Expected at least one module file name"
  for n in names do
    IO.println s!"Checking {n}"
    let (a,_) ← readModuleData (System.FilePath.mk left / n)
    let (b,_) ← readModuleData (System.FilePath.mk right / n)
    ObjectCheck.compareData a b
