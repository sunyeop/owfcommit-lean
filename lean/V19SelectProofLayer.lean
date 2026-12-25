import V19SelectProofDictionary
import V19SelectProofControl

/-! Emit polynomially many controlled instructions. Each saved bit is copied to the shared enable wire and uncomputed after use. -/
namespace OwfCommit.V19SelectProofLayer

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19RoutineProofPredicate (Checks branch natEq natLt iteWord transfer)
open V19RoutineProofSum (numEq)
open V19RoutineProofEqual (words)
open V19RoutineProofFrame (leading leading_pack)
open V19RoutineProofScan (prefixLen wrap project)
open V19RoutineProofSequence (serial chunk total cost Data)
open V19FiniteGateSet
open V19GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofField (tag flag after gate peek first suffix unary)
open V19DecodeProofList (Commands)
open V19RoutineProofGather (gather)
open V19RoutineProofList (concatenate)
open V19RoutineProofData (singleton)
open V19SelectProofCommands (Byte one cons flat substitute cnot toffoli)
open V19SelectProofNative (rotate lifted)
open V19AdaptiveInstructionLayerDictionary (instructions)
open V19AdaptiveOpcode (Count)
open V19DecodeProofWalk (Steps)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19AdaptiveInstructionLayer.block
  OwfCommit.V19AdaptiveInstructionLayer.latch from V19AdaptiveInstructionLayer

def choices (q m : ℕ) := (List.finRange m).flatMap fun _ => instructions q
abbrev sizeOfBank (q m : ℕ) := (choices q m).length
def bank (q m : ℕ) (i : Fin (sizeOfBank q m)) : Steps q := [(choices q m).get i]
def layer (q m : ℕ) := V19AdaptiveInstructionLayer.word (bank q m)

theorem size_eq (q m : ℕ) : sizeOfBank q m = m * Count q := by
  simp [sizeOfBank,choices,List.length_flatMap,Count]

def wrapped (q s i : ℕ) (g : RawStep) :=
  let latch : RawStep := ⟨.cnot (q+i) (q+s),false⟩
  [latch] ++ lifted (q+s) g ++ [latch]

theorem raw_block {q s : ℕ} (i : Fin s) (g : Step gates (2^q)) :
    (OwfCommit.V19AdaptiveInstructionLayer.block i [g]).map rawStep = wrapped q s i.val (rawStep g) := by
  rw [OwfCommit.V19AdaptiveInstructionLayer.block,List.map_append,List.map_append,V19SelectProofNative.word]
  simp only [V19CHVStartupWirePadding.padWord,List.map_cons,List.map_nil,V19CHVStartupWirePadding.padStep_raw,
    List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem raw_layer (q m : ℕ) :
    (layer q m).map rawStep =
      (List.finRange (sizeOfBank q m)).flatMap (fun i =>
        wrapped q (sizeOfBank q m) i.val (rawStep ((choices q m).get i))) := by
  simp only [layer,bank,V19AdaptiveInstructionLayer.word,List.map_flatMap,raw_block]

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

theorem selection (input : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n)) :
    Commands r u (fun x => (choices (q x) (n x)).map rawStep) := by
  simp only [choices,List.map_flatMap]
  exact flat input N (f := fun x _ => (instructions (q x)).map rawStep)
    (V19SelectProofDictionary.physical (room input N) (lift input N Q))

theorem extent (input : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n)) :
    Computes r u (digits fun x => sizeOfBank (q x) (n x)) :=
  numEq (V19RoutineProofSequence.count input (selection input Q N)) (fun _ => List.length_map _)

theorem wrapOne (input : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n))
    (A : Computes r u (digits a)) (S : Byte r u s) :
    Commands r u (fun x => wrapped (q x) (n x) (a x) (s x)) := by
  have L := one input (cnot input (f := fun _ => false) (literal input [false]) (plus input Q A) (plus input Q N))
  exact concatenate input (concatenate input L (V19SelectProofControl.gated input (plus input Q N) S)) L

theorem emit (input : Fits r u) (Q : Computes r u (digits q)) (N : Computes r u (digits n)) :
    Commands r u (fun x => (layer (q x) (n x)).map rawStep) := by
  let m := fun x => sizeOfBank (q x) (n x)
  let p := fun i : Range m => i.1
  let l := fun x => (choices (q x) (n x)).map rawStep
  have M := extent input Q N
  have h := room input M
  have J := V19CircuitProofTable.index input M
  have L := selection input Q N
  let j := fun i : Range m => (⟨i.2.val,by simpa only [l,List.length_map] using i.2.isLt⟩ :
    Fin (l (p i)).length)
  have S := V19RoutineProofSequence.get h (l := fun i => l (p i)) (e := fun _ => encodeStep)
    (i := j) ((V19RoutineProofPair.tail h).seq (L.restrict p)) J
  have G : Byte (source m r) (extended m u) (fun i => rawStep ((choices (q i.1) (n i.1)).get i.2)) := by
    apply S.output
    intro i
    simp only [l,p,j,List.get_eq_getElem,List.getElem_map]
  simp only [raw_layer]
  exact flat input M (f := fun x i =>
    wrapped (q x) (m x) i.val (rawStep ((choices (q x) (n x)).get i)))
    (wrapOne h (lift input M Q) (lift input M M) J G)

end OwfCommit.V19SelectProofLayer
