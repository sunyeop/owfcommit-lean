import V19EndProofPosition
import V19EndTableProofInput
import V19ClosingProofGuard

/-! A single input type for all closing queries at every length. Its
serialization includes the full classical query, so the resulting
compiler is independent of any subsequent scheduling or cost bounds. -/
namespace OwfCommit.V19EndProofInstance
open ClassicalInteraction V19EndProofModel
open V19UniformSender (Program memory)
open V19KeyInjection (Tape)
open V19PublicKey V19IndexedWireHash
open V19StackProofCode V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofJoin
open V19RoutineProofHistory (History)
open V19FlowProofSpec (record)
open V19EndTableProofInput (packet)
open V19FairTapeMachine (WidthCode)
open V19EndProofDilation (implementation)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

structure Query {d : ℕ → ℕ} {F : NativeTargetHash.Family} (I : Index F)
    (f : FunctionFamily d) where
  n : ℕ
  i : Fin ((V19Grid.schedule I.wire f).copies.count n)
  tape : Tape (V19Grid.schedule I.wire f) n
  a : Bits (F.width n)
  entry : Option (Bits (F.width n))
  t : Transcript
  c : Message
  pol : Bool
  positive : 1 ≤ n

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (H : Program) (x : Query I f)

def pos : Position I f H x.n := ⟨x.tape,x.t,x.c,(sender I f H x.n).initial⟩

def parsed : Option (Parsed I f H x.n x.i (pos H x)) :=
  V19SenderCollision.parse (V19Grid.schedule I.wire f) (V19Abort.rule I.wire f)
    (sender I f H x.n) x.n x.i (pos H x)

abbrev matchesKey (D : Parsed I f H x.n x.i (pos H x)) : Prop :=
  x.entry = some x.a ∧ F.targetHashGame.hash x.n
    (V19RecordedCollision.tapeKey I f x.n x.i x.tape) x.a = D.head.hash

def valid : Bool := (parsed H x).any (fun D => decide (matchesKey H x D))

abbrev Case (I : Index F) (f : FunctionFamily d) (H : Program) :=
  {x : Query I f // valid H x = true}

def script (blank : Fin (memory H x.n)) :=
  V19UniformCollisionReadout.terminalCode I f (sender I f H x.n) (V19Abort.rule I.wire f)
    x.n x.i (implementation (protocol I f) H x.n) x.pol x.positive blank
    x.tape x.a x.entry x.t x.c

theorem script_eq (blank : Fin (memory H x.n)) :
    script H x blank = match parsed H x with
    | none => V19HeavyParentInstrument.Program.pure none _
    | some D => if matchesKey H x D then actual H (pos H x) D x.positive x.a x.pol blank
      else V19HeavyParentInstrument.Program.pure none _ := by
  unfold script V19UniformCollisionReadout.terminalCode
  dsimp only
  split
  · rename_i h
    rw [show parsed H x = none from h]
  · rename_i D h
    rw [show parsed H x = some D from h]
    rfl

theorem missing (blank : Fin (memory H x.n)) (no : ¬ valid H x = true) :
    script H x blank = V19HeavyParentInstrument.Program.pure none _ := by
  rw [script_eq]
  unfold valid at no
  cases h : parsed H x with
  | none => rfl
  | some D =>
    simp only [h,Option.any_some,decide_eq_true_eq] at no
    exact ite_eq_right no

variable (q : Case I f H)

theorem present : ∃ D, parsed H q.val = some D ∧ matchesKey H q.val D := by
  have h := q.property
  unfold valid at h
  cases e : parsed H q.val with
  | none => simp [e] at h
  | some D =>
    simp only [e,Option.any_some,decide_eq_true_eq] at h
    exact ⟨D,rfl,h⟩

def field := (present H q).choose

theorem parse_eq : parsed H q.val = some (field H q) := (present H q).choose_spec.1

theorem transcript : (field H q).transcript = (pos H q.val).transcript :=
  V19SenderCollision.parse_transcript _ _ _ _ _ _ (parse_eq H q)

theorem success (blank : Fin (memory H q.val.n)) :
    script H q.val blank =
      actual H (pos H q.val) (field H q) q.val.positive q.val.a q.val.pol blank := by
  rw [script_eq,parse_eq]
  exact ite_eq_left (present H q).choose_spec.2

def inputWord := packet x.n x.i.val (List.ofFn x.tape) (List.ofFn x.a) (record x.entry) x.t x.c x.pol
def size := (inputWord x).length

end
end OwfCommit.V19EndProofInstance
