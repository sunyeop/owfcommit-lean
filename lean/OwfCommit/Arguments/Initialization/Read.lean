import OwfCommit.Arguments.Initialization.Observe
import OwfCommit.Arguments.Initialization.Stream
import OwfCommit.Arguments.Implementation.Jobs

/-! Recover the public parameter and every recorded slot from the
sender observer's encoded environment index. -/
namespace OwfCommit.ProverInitializationRead

open ClassicalInteraction HamiltonianProtocol MatrixGuess ArgumentReduction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit byTest casesOf defaultCase)
open HonestImplementationBits (len)
open ProverInitializationScript (History Script readout)
open RoundSchedulePlan (bytes bytes_length)
open VerifierInputList (Commands)
open VerifierInputLoad (instructions gatesOf)
open FiniteGateSet (basis)
open SharedOpeningProgram (Hardware Query Program adaptivePhysical guarded sourcePhysical)
open SenderMachine (memory width)
open GraphWire (frame)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false


open UniformWordMachine (Machine)
open CoherentSimulationShape (Setup workspace)
open ProverInitializationTape (Tape)
open ProverInitializationObserve (history tape)
open ArgumentImplementationJobs (Outcome readBytes read_room unary_room)
open GateStream (unary)
open NPRowCodec (encodeNat)
open ArgumentImplementationFields (measured parameter)

section Input
variable (e : ℕ → ℕ)

theorem opening (E : Computes id unary (digits e)) :
    Fits (fun i : Outcome e => i.1) (readBytes unary e) ∧
    Computes (fun i : Outcome e => i.1) (readBytes unary e) (digits fun i => i.1) ∧
    Computes (fun i : Outcome e => i.1) (readBytes unary e)
      (fun i => List.ofFn ((basis (e i.1)).symm i.2)) := by
  have base : Fits id unary := unary_room id
  have F := read_room (n := id) (u := unary) (e := e) base (size base E)
  obtain ⟨N,V⟩ := parameter (n := fun i : Outcome e => i.1)
    (w := fun i => encodeNat i.2.val) F (identity _ _)
  have U := VerifierInputField.unary F N
  exact ⟨F,N,measured (n := fun i : Outcome e => e i.1) (i := fun i => i.2)
    F (U.seq (E.restrict (fun i : Outcome e => i.1))) V⟩

end Input

variable (B : ℕ → Setup) (M : Machine)

abbrev env (i : ℕ) := workspace (B i) M + 2

abbrev I := Outcome (env B M)

abbrev time (i : I B M) := i.1

abbrev request : I B M → Word := readBytes unary (env B M)

abbrev recover (i : I B M) := history (B i.1) M i.2

theorem parse
    (P : Computes id unary (digits fun x => (B x).p))
    (K : Computes id unary (digits fun x => (B x).k))
    (T : Computes id unary (digits fun x => (B x).t))
    (C : Computes id unary (digits fun x => (B x).c))
    (H : Computes id unary (fun x => (B x).header)) :
    Fits (time B M) (request B M) ∧
    Computes (time B M) (request B M) (digits (time B M)) ∧
    Tape (time B M) (request B M) (recover B M) := by
  have base : Fits id unary := unary_room id
  have E : Computes id unary (digits (env B M)) :=
    ProverInitializationStream.env B M base P K T C H
  obtain ⟨F,N,Y⟩ := opening (env B M) E
  have U := VerifierInputField.unary F N
  exact ⟨F,N,tape M (fun i : I B M => B i.1) (i := fun i => i.2) F
    (U.seq (T.restrict (time B M))) (U.seq (K.restrict (time B M)))
    (U.seq (C.restrict (time B M))) (U.seq (H.restrict (time B M))) Y⟩

end
end OwfCommit.ProverInitializationRead
