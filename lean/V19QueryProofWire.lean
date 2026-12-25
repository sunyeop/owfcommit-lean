import V19QueryProofHistory

/-! Generate each verifier request in its native query encoding. Raw
reply and delivery payloads are framed unchanged. -/
namespace OwfCommit.V19QueryProofWire

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (logTwo numEq testLt modulo)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (wrap project)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data serial)
open V19HonestProofCases (Bit)
open V19NPRowCodec (encodeNat encodeTranscript)
open HamiltonianProtocol MatrixGuess GuessCircuitCost
open V19AdaptiveVerifierProgram (History request)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open V19AdaptiveVerifierQuery (Phase Query)
open V19QueryProofHistory (Stored Table read stopped)
open V19QueryProofBinary (numberField transcript count vector_eq)
open private OwfCommit.V19AdaptiveVerifierQuery.Query.encodeHistory
  OwfCommit.V19AdaptiveVerifierQuery.Query.encodePhase from V19AdaptiveVerifierQuery
open private OwfCommit.GraphWire.edgeVector from GraphWire

def phase (p : Phase) := OwfCommit.V19AdaptiveVerifierQuery.Query.encodePhase p

def history {h : ℕ} (t : Commitments h) := OwfCommit.V19AdaptiveVerifierQuery.Query.encodeHistory t

variable {X : Type} {r j : X → ℕ} {u m : X → Word} {J : X → Round}
    {hist : ∀ x, History (J x).h} {t : X → Transcript} {p : X → Phase}

theorem tableWire (input : Fits r u) (N : Computes r u (digits fun x => entries (J x).h))
    (T : Table r u hist) : Computes r u (fun x => history (hist x).commitments) := by
  let f := fun x (i : Fin (entries (J x).h)) =>
    (hist x).commitments ((edgeOrder (J x).h).get i)
  have L := transcript (t := fun i : Range (fun x => entries (J x).h) => f i.1 i.2) (room input N) T
  apply (table (f := fun x i => encodeTranscript (f x i)) input N L).output
  intro x
  exact (vector_eq encodeTranscript (OwfCommit.GraphWire.edgeVector (hist x).commitments)).symm

theorem assemble (input : Fits r u)
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (N : Computes r u (digits fun x => entries (J x).h))
    (T : Table r u hist) (S : Computes r u (fun x => stopped (hist x).stopped))
    (P : Computes r u (fun x => phase (p x))) :
    Computes r u (fun x => (request (J x) (hist x) (p x)).encode) :=
  cat input P (cat input (wrap input R) (cat input (tableWire (J := J) input N T) S))

theorem requestWire (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (H : Stored r u hist) (P : Computes r u (fun x => phase (p x))) :
    Computes r u (fun x => (request (J x) (hist x) (p x)).encode) := by
  obtain ⟨T,S⟩ := read input H
  have N := count input (R.compose (f := J) V19RoundProofInput.vertices scale)
  exact assemble (J := J) (hist := hist) input R N T S P

theorem reply (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (H : Stored r u hist) (I : Computes r u (digits j)) (T : V19RoutineProofHistory.History r u t)
    (M : Computes r u m) :
    Computes r u (fun x => (request (J x) (hist x) (.reply (j x) (t x) (m x))).encode) :=
  requestWire (J := J) (hist := hist) (p := fun x => .reply (j x) (t x) (m x)) input scale R H
    (cat input (literal input [false,false])
      (cat input (cat input (numberField input I) (transcript input T)) (wrap input M)))

theorem challenge (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) .challenge).encode) :=
  requestWire (J := J) (hist := hist) (p := fun _ => .challenge) input scale R H
    (literal input [false,true])

theorem abort (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) .abort).encode) :=
  requestWire (J := J) (hist := hist) (p := fun _ => .abort) input scale R H
    (literal input [true,true])

theorem deliver (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x)))
    (H : Stored r u hist) (M : Computes r u m) :
    Computes r u (fun x => (request (J x) (hist x) (.deliver (m x))).encode) :=
  requestWire (J := J) (hist := hist) (p := fun x => .deliver (m x)) input scale R H
    (cat input (literal input [true,false]) (wrap input M))

end OwfCommit.V19QueryProofWire
