import V19SelectProofCommands
import V19SelectProofNative
import V19AdaptiveOpcode

/-! Uniform enumeration of the existing width-indexed physical instruction dictionary, including its exact order and duplicate-address filter. -/
namespace OwfCommit.V19SelectProofDictionary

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
open V19AdaptiveInstructionLayerDictionary (rawCandidates instructions)
open V19RoutineProofSum (floor modulo)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.V19AdaptiveInstructionLayerDictionary.pair
  OwfCommit.V19AdaptiveInstructionLayerDictionary.triple
  OwfCommit.V19AdaptiveInstructionLayerDictionary.candidates from V19AdaptiveInstructionLayerDictionary

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

theorem direction (input : Fits r u) (Q : Computes r u (digits q)) (inv : Bool) :
    Commands r u (fun x => (OwfCommit.V19AdaptiveInstructionLayerDictionary.candidates (q x)).map (fun g => ⟨g,inv⟩)) := by
  have h := room input Q
  have I := V19CircuitProofTable.index input Q
  have O := literal h [inv]
  have H : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.h i,inv⟩)) :=
    V19RoutineProofData.vector input Q (V19SelectProofCommands.h h O I)
  have T : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.t i,inv⟩)) :=
    V19RoutineProofData.vector input Q (V19SelectProofCommands.t h O I)
  have Xg : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.x i,inv⟩)) :=
    V19RoutineProofData.vector input Q (V19SelectProofCommands.x h O I)
  have N := times input Q Q
  have h2 := room input N
  have K := V19CircuitProofTable.index input N
  have U := lift input N Q
  have C : Commands r u (fun x => List.ofFn (fun i : Fin (q x*q x) =>
      ⟨.cnot (OwfCommit.V19AdaptiveInstructionLayerDictionary.pair (q x) i).1 (OwfCommit.V19AdaptiveInstructionLayerDictionary.pair (q x) i).2,inv⟩)) := by
    apply V19RoutineProofData.vector input N
    exact cnot h2 (f := fun _ => inv) (literal h2 [inv]) (floor h2 K U) (modulo h2 K U)
  have M := times input Q N
  have h3 := room input M
  have J := V19CircuitProofTable.index input M
  have W := lift input M N
  have V := lift input M Q
  have D : Commands r u (fun x => List.ofFn (fun i : Fin (q x*(q x*q x)) =>
      ⟨.toffoli (OwfCommit.V19AdaptiveInstructionLayerDictionary.triple (q x) i).1 (OwfCommit.V19AdaptiveInstructionLayerDictionary.triple (q x) i).2.1 (OwfCommit.V19AdaptiveInstructionLayerDictionary.triple (q x) i).2.2,inv⟩)) := by
    apply V19RoutineProofData.vector input M
    exact toffoli h3 (f := fun _ => inv) (literal h3 [inv])
      (floor h3 J W) (floor h3 (modulo h3 J W) V) (modulo h3 (modulo h3 J W) V)
  apply (concatenate input (concatenate input (concatenate input (concatenate input H T) Xg) C) D).output
  intro x
  simp only [OwfCommit.V19AdaptiveInstructionLayerDictionary.candidates,List.map_append,List.map_ofFn,Function.comp_def]

theorem enum (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => rawCandidates (q x)) :=
  concatenate input (direction input Q false) (direction input Q true)

theorem filter (p : ℕ) (cs : List RawStep) :
    (cs.filterMap (decodeStep p)).map rawStep = cs.filter (fun s => s.gate.valid p) := by
  induction cs with
  | nil => rfl
  | cons a l ih =>
    have h : a.gate.valid p = (decodeStep p a).isSome := by simp [Raw.valid,decodeStep]
    cases e : decodeStep p a with
    | none => simp only [List.filterMap_cons,List.filter_cons,h,e,Option.isSome_none,Bool.false_eq_true,
        ite_false,ih]
    | some b => simp [e,h,ih,V19GateStreamPaddingBytecode.rawStep_of_decodeStep e]

theorem physical (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (instructions (q x)).map rawStep) := by
  simp only [instructions,filter]
  apply V19RoutineProofData.select input (enum input Q)
  intro Y p w a h U E
  apply (V19DecodeProofStep.valid h E (U.seq (Q.restrict p))).output
  intro y
  have e := V19DecodeProofField.peek_ok (a y) []
  rw [List.append_nil] at e
  simp only [e]

end OwfCommit.V19SelectProofDictionary
