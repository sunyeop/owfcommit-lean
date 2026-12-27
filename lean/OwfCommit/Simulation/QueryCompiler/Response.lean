import OwfCommit.Simulation.QueryCompiler.Payload
import OwfCommit.Simulation.QueryCompiler.Sender
import OwfCommit.Simulation.QueryCompiler.Wire

/-! Exact terminal messages from a public round, rank-decoder table,
the original edge tapes, and the actual transcripts. -/
namespace OwfCommit.VerifierQueryResponse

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
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open VerifierQueryEdge (Permutation)
open VerifierQueryBinary (count)
open VerifierQuerySender (Tapes reveal)
open VerifierQueryHistory (Table Stored read)
open VerifierQueryPayload (vertices witness marked)
open HonestImplementationWire (Implementation)
open SimulatorCoinsTrial (graph)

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
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (C : Table r u hist) :
    Computes r u (fun x => AdaptiveVerifierTree.fullMessage P (J x) (π x)
      Finset.univ (fun e => tapes x e.val) (hist x)) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have N := R.compose (f := J) RoundInputCodeInput.parameter scale
  have K := count input H
  have B := VerifierQueryGraph.graphTable (J := J) input scale R T
    (HonestImplementationCases.no input)
  let f := fun x => relabelGraph (π x) (J x).graph
  have V := openings (J := J) (tapes := tapes) (hist := hist) E (f := f) input N K Z C B
  let words := fun x (i : Fin (entries (J x).h)) =>
    let e := (edgeOrder (J x).h).get i
    GraphWire.frame (witness P (J x) (tapes x) (hist x) e (f x e))
  have A := table (f := words) input K (wrap (room input K) V)
  have L := vertices input H T
  exact (cat input (literal input [false]) (cat input L A)).output
    (fun x => (VerifierQueryPayload.full P (J x) (π x) (tapes x) (hist x)).symm)

theorem cycleMessage (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (C : Table r u hist) :
    Computes r u (fun x => AdaptiveVerifierTree.cycleMessage P (J x) (orderedCycle (π x))
      (fun e => tapes x e.val) (hist x)) := by
  have H := R.compose (f := J) RoundInputCodeInput.vertices scale
  have N := R.compose (f := J) RoundInputCodeInput.parameter scale
  have K := count input H
  have D := room input K
  have B := VerifierQueryGraph.graphTable (J := J) input scale R T
    (HonestImplementationCases.yes input)
  have V := openings (J := J) (tapes := tapes) (hist := hist) E (f := fun _ _ => true)
    input N K Z C (literal D [true])
  have M := byBit D B (cat D (literal D [true]) (wrap D V)) (literal D [false])
  let words := fun x (i : Fin (entries (J x).h)) =>
    let e := (edgeOrder (J x).h).get i
    marked (decide (e ∈ orderedCycle (π x))) (witness P (J x) (tapes x) (hist x) e true)
  have A := table (f := words) input K M
  exact (cat input (literal input [true]) A).output
    (fun x => (VerifierQueryPayload.cycle P (J x) (π x) (tapes x) (hist x)).symm)

noncomputable def response (P : BitProtocol) (J : Round) (g : Bool) (π : Relabeling J.h)
    (tapes : TapeVector P J.n J.h) (hist : History J.h) : Message :=
  if g then AdaptiveVerifierTree.cycleMessage P J (orderedCycle π) (fun e => tapes e.val) hist
  else AdaptiveVerifierTree.fullMessage P J π Finset.univ (fun e => tapes e.val) hist

theorem message (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (G : Bit r u g) (H : Stored r u hist) :
    Computes r u (fun x => response P (J x) (g x) (π x) (tapes x) (hist x)) := by
  have C := (read input H).1
  have A := cycleMessage (J := J) (tapes := tapes) (hist := hist) E input scale R T Z C
  have B := fullMessage (J := J) (tapes := tapes) (hist := hist) E input scale R T Z C
  exact byBit input G A B

theorem terminal (E : Implementation P) (input : Fits r u) (scale : Poly r (fun x => (J x).size))
    (R : Computes r u (fun x => RoundInput.input (J x))) (T : Permutation r u π)
    (Z : Tapes r u (J := J) (P := P) tapes) (G : Bit r u g) (H : Stored r u hist) :
    Computes r u (fun x => (request (J x) (hist x) (.deliver
      (response P (J x) (g x) (π x) (tapes x) (hist x)))).encode) :=
  VerifierQueryWire.deliver (J := J) (hist := hist) input scale R H
    (message (J := J) (tapes := tapes) (hist := hist) E input scale R T Z G H)

end OwfCommit.VerifierQueryResponse
