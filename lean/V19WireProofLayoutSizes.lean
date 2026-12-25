import V19WireProofLayoutMap
import V19DecodeProofBlock

/-! Recover the controller's exact wire count and commands by running the
typed decoder on the uniformly emitted reversible program. -/
namespace OwfCommit.V19WireProofLayoutSizes

open V19StackProofCode V19StackProofUnary
open V19RoutineProofCalc V19RoutineProofJoin V19RoutineProofSub V19RoutineProofMul
open V19RoutineProofLoop
open V19RoutineProofSum (numEq)
open V19CircuitProofTable (room lift source extended)
open V19DecodeProofBlock (Fields typed)
open V19CoherentProofShape (Setup reads outputs work bank localWidth workspace physical local_eq)
open V19GateStream (Block decode_encode)
open V19ReversibleOWF (compileAtWidth)
open V19UniformWordMachine (Machine)

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r : X → ℕ} {u : X → Word} {B : X → Setup}

/-- Address arithmetic depends on the length of the header alone. -/
structure Sizes (r : X → ℕ) (u : X → Word) (B : X → Setup) : Prop where
  input : Fits r u
  p : Computes r u (digits fun x => (B x).p)
  k : Computes r u (digits fun x => (B x).k)
  t : Computes r u (digits fun x => (B x).t)
  c : Computes r u (digits fun x => (B x).c)
  header : Computes r u (digits fun x => (B x).header.length)

theorem Sizes.indexed (S : Sizes r u B) :
    Sizes (source (fun x => (B x).t) r) (extended (fun x => (B x).t) u)
      (fun i => B i.1) :=
  ⟨room S.input S.t, lift S.input S.t S.p, lift S.input S.t S.k, lift S.input S.t S.t,
    lift S.input S.t S.c, lift S.input S.t S.header⟩

theorem Sizes.bankDigits (S : Sizes r u B) :
    Computes r u (digits fun x => bank (B x)) :=
  V19SelectProofLayer.extent S.input (plus S.input S.p S.k) S.k

theorem Sizes.readDigits (S : Sizes r u B) :
    Computes r u (digits fun x => reads (B x)) := by
  have h := S.input
  exact plus h (plus h (plus h S.header (plus h S.t (number h 1))) S.c) (times h S.t S.k)

theorem Sizes.outputDigits (S : Sizes r u B) :
    Computes r u (digits fun x => outputs (B x)) :=
  plus S.input (number S.input 1) S.bankDigits

def controller (b : Setup) (M : Machine) : Block :=
  ⟨localWidth b M, compileAtWidth M (reads b) (outputs b), [], []⟩

theorem Sizes.native (S : Sizes r u B) (M : Machine) :
    Fields r u (fun x => controller (B x) M) :=
  typed S.input (V19CircuitProofNative.generate S.input S.readDigits S.outputDigits M)
    (fun _ => decode_encode _)

theorem Sizes.localDigits (S : Sizes r u B) (M : Machine) :
    Computes r u (digits fun x => localWidth (B x) M) :=
  (S.native M).qubits

theorem Sizes.workDigits (S : Sizes r u B) (M : Machine) :
    Computes r u (digits fun x => work (B x) M) := by
  have h := S.input
  apply numEq (minus h (minus h (minus h (S.localDigits M) (number h 1))
    S.outputDigits) S.readDigits)
  intro x
  rw [local_eq, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_cancel_left]

theorem Sizes.workspaceDigits (S : Sizes r u B) (M : Machine) :
    Computes r u (digits fun x => workspace (B x) M) :=
  plus S.input (plus S.input (number S.input 1) (S.localDigits M)) (number S.input 1)

theorem Sizes.physicalDigits (S : Sizes r u B) (M : Machine) :
    Computes r u (digits fun x => physical (B x) M) :=
  plus S.input (plus S.input S.p (S.workspaceDigits M)) (number S.input 2)

end
end OwfCommit.V19WireProofLayoutSizes
