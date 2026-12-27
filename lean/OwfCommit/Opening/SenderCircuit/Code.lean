import OwfCommit.Simulation.VerifierInput.Source
import OwfCommit.Simulation.QueryCompiler.Binary
import OwfCommit.Model.SenderMachine

/-! Generate the native sender's physical operation and its guarded
observer request, for every transcript and control value. -/
namespace OwfCommit.SenderCircuitCode

open ClassicalInteraction
open StackProgramCode (Word)
open StackProgramUnary (ones)
open WordAlgorithmCalc WordAlgorithmJoin
open WordAlgorithmRelease (literal)
open WordAlgorithmTrace (record)
open WordAlgorithmScan (wrap)
open GateArithmeticPacket (cat)
open VerifierInputLoad (gatesOf instructions env enabled)
open VerifierInputList (Commands)
open VerifierInputField (unary)
open WordAlgorithmSequence (serial)
open GateStream (encodeStep)
open SenderMachine (Program Query operation width source memory)
open SharedOpeningProgram (adaptive)
open NPRowCodec (encodeNat encodeTranscript)

set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n j : X → ℕ} {u c : X → Word} {t : X → Transcript}
    {q : X → Query}

theorem initial (A : Program) (input : Fits r u) (N : Computes r u (digits n)) :
    Computes r u (digits fun i => width A (n i)) ∧
    Computes r u (digits fun i => (source A (n i)).word.env) ∧
    Commands r u (fun i => gatesOf (some (source A (n i)).word)) :=
  VerifierInputSource.source input A N

abbrev Generated (A : Program) (r : X → ℕ) (u : X → Word) (n : X → ℕ) (q : X → Query) : Prop :=
  Computes r u (digits fun i => (operation A (n i) (q i)).1.env) ∧
  Commands r u (fun i => gatesOf (some (operation A (n i) (q i)).1)) ∧
  Computes r u (fun i => (operation A (n i) (q i)).2)

theorem generate (A : Program) (input : Fits r u) (N : Computes r u (digits n))
    (V : Computes r u (fun x => (q x).encode)) : Generated A r u n q := by
  have D := (initial A input N).1
  have e (i : X) : Nat.clog 2 (memory A (n i)) = width A (n i) := by
    exact Nat.clog_pow _ _ Nat.one_lt_two
  have L := VerifierInputLoad.describe A input V N (d := fun i => memory A (n i))
    (fun i => by rw [e]) (WordAlgorithmSum.numEq D (fun i => (e i).symm))
  have B := WordAlgorithmBit.byBit input L.ready
    (cat input (literal input [true]) V) (literal input [false])
  refine ⟨L.space.output ?_,L.steps.output ?_,B.output ?_⟩
  all_goals
    intro i
    dsimp only [digits,operation]
    cases h : adaptive A (n i) (memory A (n i)) (q i).encode <;> rfl

theorem payload (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun i => record (t i))) (C : Computes r u c) :
    Computes r u (fun i => GateStream.unary (n i) ++ encodeTranscript (t i) ++
      GraphWire.frame (c i)) :=
  cat input (cat input (unary input N) (VerifierQueryBinary.transcript input T)) (wrap input C)

theorem send (A : Program) (input : Fits r u) (N : Computes r u (digits n))
    (J : Computes r u (digits j)) (T : Computes r u (fun i => record (t i)))
    (C : Computes r u c) :
    Generated A r u n (fun i => .send (n i) (j i) (t i) (c i)) :=
  generate A input N (cat input (literal input [false,true,false])
    (cat input (VerifierQueryBinary.numberField input J) (payload input N T C)))

theorem prepare (A : Program) (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun i => record (t i))) (C : Computes r u c) :
    Generated A r u n (fun i => .prepare (n i) (t i) (c i)) :=
  generate A input N (cat input (literal input [false,true,true]) (payload input N T C))

theorem read (A : Program) (input : Fits r u) (N : Computes r u (digits n))
    (T : Computes r u (fun i => record (t i))) (C : Computes r u c) :
    Generated A r u n (fun i => .read (n i) (t i) (c i)) :=
  generate A input N (cat input (literal input [true,false]) (payload input N T C))

end OwfCommit.SenderCircuitCode
