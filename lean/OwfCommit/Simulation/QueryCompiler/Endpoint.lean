import OwfCommit.Simulation.QueryCompiler.Packet
import OwfCommit.Protocol.HonestImplementation.Machines

/-! A single polynomially clocked stack machine produces the exact query
for any of the four stages. Its clock charges the round size and the
length of the actual data, including arbitrary transcript bytes. -/
namespace OwfCommit.VerifierQueryEndpoint

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (logTwo numEq testLt modulo)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (wrap project)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data serial)
open HonestImplementationCases (Bit)
open NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 250000
set_option backward.isDefEq.respectTransparency false

open VerifierQueryPacket
open HonestImplementationWire (Implementation)
open RoundScheduleControl (Draw)
open UniformWordMachine (Machine)
open PublicHashKey (Index)
open IndexedWireHash (Code)
open FairTapeMachine (WidthCode)

noncomputable section

variable {P : BitProtocol} {X : Type} {r : X → ℕ} {u : X → Word} {q : X → Call P}

theorem reply (E : Implementation P) (input : Fits r u)
    (bound : Poly r (fun x => (q x).round.size)) (F : Fields r u q)
    (z : ∀ x, Fin (entries (q x).round.h) × Transcript)
    (h : ∀ x, session (q x).stage = some (z x)) :
    Computes r u (fun x => result (q x)) := by
  have eq (x : X) := session_iff.mp (h x)
  have V : Computes r u (pair (fun x => (z x).1.val) (fun x => record (z x).2)) := by
    apply (drop input F.stage (number input 1)).output
    intro x
    rw [eq]
    rfl
  have B := fits_of_computes V input
  have I := V.seq (WordAlgorithmPair.head B)
  have C := V.seq (WordAlgorithmPair.tail B)
  apply (VerifierQueryDraw.reply (D := fun x => (q x).draw) (i := fun x => (z x).1)
    (t := fun x => (z x).2) (hist := fun x => (q x).saved)
    E input bound F.round F.draw I C F.saved).output
  intro x
  rw [result,eq]
  rfl

theorem finish (E : Implementation P) (input : Fits r u)
    (bound : Poly r (fun x => (q x).round.size)) (F : Fields r u q)
    (h : ∀ x, session (q x).stage = none) :
    Computes r u (fun x => result (q x)) := by
  have yes := WordAlgorithmEqual.words input F.stage (literal input [false,true,false])
  have stop := WordAlgorithmEqual.words input F.stage (literal input [false,false,true])
  have A := VerifierQueryDraw.terminal (D := fun x => (q x).draw)
    (hist := fun x => (q x).saved) E input bound F.round F.draw F.saved
  have B := VerifierQueryWire.abort (hist := fun x => (q x).saved)
    input bound F.round F.saved
  have C := VerifierQueryWire.challenge (hist := fun x => (q x).saved)
    input bound F.round F.saved
  apply (iteWord input yes A (iteWord input stop B C)).output
  intro x
  have no := h x
  dsimp only [result]
  cases eq : (q x).stage with
  | reply i t => rw [eq] at no; contradiction
  | challenge => rfl
  | abort => rfl
  | deliver => rfl

theorem compute (E : Implementation P) (input : Fits r u)
    (bound : Poly r (fun x => (q x).round.size)) (F : Fields r u q) :
    Computes r u (fun x => result (q x)) := by
  apply HonestImplementationCases.casesOf input (isReply input F)
  · intro Y p z h
    exact reply E (input.restrict p) (bound.restrict p) (F.restrict p) z h
  · intro Y p h
    exact finish E (input.restrict p) (bound.restrict p) (F.restrict p) h

theorem capacity : Fits (@scale P) encode :=
  (self _).mono (fun _ => Nat.le_add_left ..)

theorem sizeBound : Poly (@scale P) (fun c => c.round.size) :=
  (self _).mono (fun _ => Nat.le_add_right ..)

theorem query (E : Implementation P) :
    Computes (@scale P) encode result :=
  compute (q := id) E capacity sizeBound (unpack (q := id) capacity sizeBound (identity _ _))

theorem answer (E : Implementation P) :
    Computes (@scale P) encode (fun c => c.draw.message c.saved) := by
  have F : Fields (@scale P) encode (fun c => c) :=
    unpack (q := fun c => c) capacity sizeBound (identity _ _)
  exact VerifierQueryDraw.message (X := Call P) (r := scale) (u := encode)
    (J := Call.round) (D := Call.draw) (hist := Call.saved)
    E capacity sizeBound F.round F.draw F.saved

structure Machines (P : BitProtocol) where
  verifierQuery : Machine
  proverAnswer : Machine
  query_ok : ∀ c : Call P, Outputs verifierQuery (scale c) (encode c) (result c)
  answer_ok : ∀ c : Call P, Outputs proverAnswer (scale c) (encode c) (c.draw.message c.saved)

theorem compile (E : Implementation P) : Nonempty (Machines P) := by
  obtain ⟨A,hA⟩ := machine (query E) (fits_of_computes (query E) capacity)
  obtain ⟨B,hB⟩ := machine (answer E) (fits_of_computes (answer E) capacity)
  exact ⟨⟨A,B,hA,hB⟩⟩

set_option maxRecDepth 2400
attribute [local irreducible] ProtocolGrid.schedule

theorem concrete {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
    (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
    (C : Code I) (W : WidthCode d) :
    Nonempty (Machines (PublicTheorem.protocol I.wire f)) :=
  compile (HonestImplementationMachines.implementation hf C W)

end
end OwfCommit.VerifierQueryEndpoint
