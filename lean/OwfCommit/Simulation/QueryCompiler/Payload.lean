import OwfCommit.Simulation.QueryCompiler.Graph

/-! Express the two terminal payloads as tables indexed by public edges.
Only selected cycle entries carry a framed opening. -/
namespace OwfCommit.VerifierQueryPayload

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

open VerifierQueryEdge (Permutation image)
open VerifierQueryBinary (vector_eq)
open AdaptiveVerifierTree (fullMessage cycleMessage)
open private OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.encodeMarked
  OwfCommit.GraphWire.cycleEntries from OwfCommit.Arguments.Graph.GraphWire

def witness (P : BitProtocol) (J : Round) (tapes : TapeVector P J.n J.h)
    (hist : History J.h) (e : Edge J.h) (b : Bool) :=
  P.openBit J.n b (tapes e) (hist.commitments e)

def marked (flag : Bool) (word : Word) : Word :=
  if flag then true :: GraphWire.frame word else [false]

theorem full (P : BitProtocol) (J : Round) (π : Relabeling J.h)
    (tapes : TapeVector P J.n J.h) (hist : History J.h) :
    fullMessage P J π Finset.univ (fun e => tapes e.val) hist =
      false :: (GraphWire.encodeVector GraphWire.encodeVertex (⇑π) ++
        (List.finRange (entries J.h)).flatMap (fun i =>
          let e := (edgeOrder J.h).get i
          GraphWire.frame (witness P J tapes hist e (relabelGraph π J.graph e)))) := by
  simp only [fullMessage,GraphWire.encode,fullAnswer,Finset.mem_univ,dite_true]
  exact congrArg (fun l => false :: (GraphWire.encodeVector GraphWire.encodeVertex (⇑π) ++ l))
    (vector_eq GraphWire.frame _)

theorem cycle (P : BitProtocol) (J : Round) (π : Relabeling J.h)
    (tapes : TapeVector P J.n J.h) (hist : History J.h) :
    cycleMessage P J (orderedCycle π) (fun e => tapes e.val) hist =
      true :: (List.finRange (entries J.h)).flatMap (fun i =>
        let e := (edgeOrder J.h).get i
        marked (decide (e ∈ orderedCycle π)) (witness P J tapes hist e true)) := by
  rw [cycleMessage,GraphWire.encode,vector_eq]
  congr 2
  funext i
  by_cases he : (edgeOrder J.h)[i.val] ∈ orderedCycle π <;>
    simp [OwfCommit.GraphWire.edgeVector,OwfCommit.GraphWire.cycleEntries,cycleAnswer,
      marked,witness,he,OwfCommit.GraphWire.encodeMarked]

variable {X : Type} {r h : X → ℕ} {u : X → Word} {π : ∀ x, Relabeling (h x)}

theorem vertices (input : Fits r u) (H : Computes r u (digits h)) (T : Permutation r u π) :
    Computes r u (fun x => GraphWire.encodeVector GraphWire.encodeVertex (⇑(π x))) := by
  let p := fun i : Range h => i.1
  have D := room input H
  have K := GateArithmeticTable.index input H
  have A := image (π := fun i => π (p i)) (a := fun i : Range h => i.2)
    D ((WordAlgorithmPair.tail D).seq (T.restrict p)) K
  have Z := uniformBits D (minus D (lift input H H) (plus D A (number D 1))) false
  have V := WordAlgorithmPair.mk D A Z
  exact (table (f := fun x i => GraphWire.encodeVertex (π x i)) input H V).output
    (fun x => (vector_eq GraphWire.encodeVertex (⇑(π x))).symm)

end OwfCommit.VerifierQueryPayload
