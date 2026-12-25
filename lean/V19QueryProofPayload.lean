import V19QueryProofGraph

/-! Express the two terminal payloads as tables indexed by public edges.
Only selected cycle entries carry a framed opening. -/
namespace OwfCommit.V19QueryProofPayload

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

open V19QueryProofEdge (Permutation image)
open V19QueryProofBinary (vector_eq)
open V19AdaptiveVerifierTree (fullMessage cycleMessage)
open private OwfCommit.GraphWire.edgeVector OwfCommit.GraphWire.encodeMarked
  OwfCommit.GraphWire.cycleEntries from GraphWire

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
  have K := V19CircuitProofTable.index input H
  have A := image (π := fun i => π (p i)) (a := fun i : Range h => i.2)
    D ((V19RoutineProofPair.tail D).seq (T.restrict p)) K
  have Z := uniformBits D (minus D (lift input H H) (plus D A (number D 1))) false
  have V := V19RoutineProofPair.mk D A Z
  exact (table (f := fun x i => GraphWire.encodeVertex (π x i)) input H V).output
    (fun x => (vector_eq GraphWire.encodeVertex (⇑(π x))).symm)

end OwfCommit.V19QueryProofPayload
