import V19QueryProofPayload
import V19QueryProofSender
import V19QueryProofWire

/-! Exact terminal messages from a public round, rank-decoder table,
the original edge tapes, and the actual transcripts. -/
namespace OwfCommit.V19QueryProofResponse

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

open V19QueryProofEdge (Permutation)
open V19QueryProofBinary (count)
open V19QueryProofSender (Tapes reveal)
open V19QueryProofHistory (Table Stored read)
open V19QueryProofPayload (vertices witness marked)
open V19HonestProofWire (Implementation)
open V19DrawProofTrial (graph)

variable {P : BitProtocol} {X : Type} {r : X → ℕ} {u : X → Word}
    {J : X → Round} {π : ∀ x, Relabeling (J x).h} {hist : ∀ x, History (J x).h}
    {g : X → Bool} {tapes : ∀ x, TapeVector P (J x).n (J x).h}

theorem openings (E : Implementation P) {f : ∀ x, Graph (J x).h} (input : Fits r u)
    (N : Computes r u (digits fun x => (J x).n))
    (K : Computes r u (digits fun x => entries (J x).h))
    (Z : Tapes r u (J := J) (P := P) tapes) (C : Table r u hist)
    (B : Given r u (fun x => entries (J x).h)
      (fun x i => [f x ((edgeOrder (J x).h).get i)])) :
    Given r u (fun x => entries (J x).h) (fun x i =>
      let e := (edgeOrder (J x).h).get i
      witness P (J x) (tapes x) (hist x) e (f x e)) := by
  let e := fun i : Range (fun x => entries (J x).h) => (edgeOrder (J i.1).h).get i.2
  exact reveal (X := Range (fun x => entries (J x).h)) E (n := fun i => (J i.1).n)
    (t := fun i => (hist i.1).commitments (e i))
    (z := fun i => tapes i.1 (e i)) (b := fun i => f i.1 (e i))
    (room input K) (lift input K N) C B Z

theorem fullMessage (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (C : Table r u hist) :
    Computes r u (fun x => V19AdaptiveVerifierTree.fullMessage P (J x) (π x)
      Finset.univ (fun e => tapes x e.val) (hist x)) := by
  have H := R.compose (f := J) V19RoundProofInput.vertices scale
  have N := R.compose (f := J) V19RoundProofInput.parameter scale
  have K := count input H
  have B := V19QueryProofGraph.graphTable (J := J) input scale R T
    (V19HonestProofCases.no input)
  let f := fun x => relabelGraph (π x) (J x).graph
  have V := openings (J := J) (tapes := tapes) (hist := hist) E (f := f) input N K Z C B
  let words := fun x (i : Fin (entries (J x).h)) =>
    let e := (edgeOrder (J x).h).get i
    GraphWire.frame (witness P (J x) (tapes x) (hist x) e (f x e))
  have A := table (f := words) input K (wrap (room input K) V)
  have L := vertices input H T
  exact (cat input (literal input [false]) (cat input L A)).output
    (fun x => (V19QueryProofPayload.full P (J x) (π x) (tapes x) (hist x)).symm)

theorem cycleMessage (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (C : Table r u hist) :
    Computes r u (fun x => V19AdaptiveVerifierTree.cycleMessage P (J x) (orderedCycle (π x))
      (fun e => tapes x e.val) (hist x)) := by
  have H := R.compose (f := J) V19RoundProofInput.vertices scale
  have N := R.compose (f := J) V19RoundProofInput.parameter scale
  have K := count input H
  have D := room input K
  have B := V19QueryProofGraph.graphTable (J := J) input scale R T
    (V19HonestProofCases.yes input)
  have V := openings (J := J) (tapes := tapes) (hist := hist) E (f := fun _ _ => true)
    input N K Z C (literal D [true])
  have M := byBit D B (cat D (literal D [true]) (wrap D V)) (literal D [false])
  let words := fun x (i : Fin (entries (J x).h)) =>
    let e := (edgeOrder (J x).h).get i
    marked (decide (e ∈ orderedCycle (π x))) (witness P (J x) (tapes x) (hist x) e true)
  have A := table (f := words) input K M
  exact (cat input (literal input [true]) A).output
    (fun x => (V19QueryProofPayload.cycle P (J x) (π x) (tapes x) (hist x)).symm)

noncomputable def response (P : BitProtocol) (J : Round) (g : Bool) (π : Relabeling J.h)
    (tapes : TapeVector P J.n J.h) (hist : History J.h) : Message :=
  if g then V19AdaptiveVerifierTree.cycleMessage P J (orderedCycle π) (fun e => tapes e.val) hist
  else V19AdaptiveVerifierTree.fullMessage P J π Finset.univ (fun e => tapes e.val) hist

theorem message (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (G : Bit r u g) (H : Stored r u hist) :
    Computes r u (fun x => response P (J x) (g x) (π x) (tapes x) (hist x)) := by
  have C := (read input H).1
  have A := cycleMessage (J := J) (tapes := tapes) (hist := hist) E input scale R T Z C
  have B := fullMessage (J := J) (tapes := tapes) (hist := hist) E input scale R T Z C
  exact byBit input G A B

theorem terminal (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => V19RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (G : Bit r u g) (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) (.deliver
      (response P (J x) (g x) (π x) (tapes x) (hist x)))).encode) :=
  V19QueryProofWire.deliver (J := J) (hist := hist) input scale R H
    (message (J := J) (tapes := tapes) (hist := hist) E input scale R T Z G H)

end OwfCommit.V19QueryProofResponse
