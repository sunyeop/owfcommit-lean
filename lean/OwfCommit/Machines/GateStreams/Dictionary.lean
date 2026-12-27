import OwfCommit.Machines.GateStreams.Commands
import OwfCommit.Machines.GateStreams.Native
import OwfCommit.Circuits.AdaptiveControl.AdaptiveOpcode

/-! Uniform enumeration of the existing width-indexed physical instruction dictionary, including its exact order and duplicate-address filter. -/
namespace OwfCommit.GateStreamCodeDictionary

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open WordAlgorithmPredicate (Checks branch natEq natLt iteWord transfer)
open WordAlgorithmSum (numEq)
open WordAlgorithmEqual (words)
open WordAlgorithmFrame (leading leading_pack)
open WordAlgorithmScan (prefixLen wrap project)
open WordAlgorithmSequence (serial chunk total cost Data)
open FiniteGateSet
open GateStream (Block rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open VerifierInputField (tag flag after gate peek first suffix unary)
open VerifierInputList (Commands)
open WordAlgorithmGather (gather)
open WordAlgorithmList (concatenate)
open WordAlgorithmData (singleton)
open GateStreamCodeCommands (Byte one cons flat substitute cnot toffoli)
open GateStreamCodeNative (rotate lifted)
open AdaptiveInstructionLayerDictionary (rawCandidates instructions)
open WordAlgorithmSum (floor modulo)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

open private OwfCommit.AdaptiveInstructionLayerDictionary.pair
  OwfCommit.AdaptiveInstructionLayerDictionary.triple
  OwfCommit.AdaptiveInstructionLayerDictionary.candidates from OwfCommit.Circuits.AdaptiveControl.AdaptiveInstructionLayerDictionary

variable {X : Type} {r n q a b c : X → ℕ} {u v : X → Word}
    {f : X → Bool} {l : X → List RawStep} {s : X → RawStep}

theorem direction (input : Fits r u) (Q : Computes r u (digits q)) (inv : Bool) :
    Commands r u (fun x => (OwfCommit.AdaptiveInstructionLayerDictionary.candidates (q x)).map (fun g => ⟨g,inv⟩)) := by
  have h := room input Q
  have I := GateArithmeticTable.index input Q
  have O := literal h [inv]
  have H : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.h i,inv⟩)) :=
    WordAlgorithmData.vector input Q (GateStreamCodeCommands.h h O I)
  have T : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.t i,inv⟩)) :=
    WordAlgorithmData.vector input Q (GateStreamCodeCommands.t h O I)
  have Xg : Commands r u (fun x => List.ofFn (fun i : Fin (q x) => ⟨.x i,inv⟩)) :=
    WordAlgorithmData.vector input Q (GateStreamCodeCommands.x h O I)
  have N := times input Q Q
  have h2 := room input N
  have K := GateArithmeticTable.index input N
  have U := lift input N Q
  have C : Commands r u (fun x => List.ofFn (fun i : Fin (q x*q x) =>
      ⟨.cnot (OwfCommit.AdaptiveInstructionLayerDictionary.pair (q x) i).1 (OwfCommit.AdaptiveInstructionLayerDictionary.pair (q x) i).2,inv⟩)) := by
    apply WordAlgorithmData.vector input N
    exact cnot h2 (f := fun _ => inv) (literal h2 [inv]) (floor h2 K U) (modulo h2 K U)
  have M := times input Q N
  have h3 := room input M
  have J := GateArithmeticTable.index input M
  have W := lift input M N
  have V := lift input M Q
  have D : Commands r u (fun x => List.ofFn (fun i : Fin (q x*(q x*q x)) =>
      ⟨.toffoli (OwfCommit.AdaptiveInstructionLayerDictionary.triple (q x) i).1 (OwfCommit.AdaptiveInstructionLayerDictionary.triple (q x) i).2.1 (OwfCommit.AdaptiveInstructionLayerDictionary.triple (q x) i).2.2,inv⟩)) := by
    apply WordAlgorithmData.vector input M
    exact toffoli h3 (f := fun _ => inv) (literal h3 [inv])
      (floor h3 J W) (floor h3 (modulo h3 J W) V) (modulo h3 (modulo h3 J W) V)
  apply (concatenate input (concatenate input (concatenate input (concatenate input H T) Xg) C) D).output
  intro x
  simp only [OwfCommit.AdaptiveInstructionLayerDictionary.candidates,List.map_append,List.map_ofFn,Function.comp_def]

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
    | some b => simp [e,h,ih,GateStreamPaddingBytecode.rawStep_of_decodeStep e]

theorem physical (input : Fits r u) (Q : Computes r u (digits q)) :
    Commands r u (fun x => (instructions (q x)).map rawStep) := by
  simp only [instructions,filter]
  apply WordAlgorithmData.select input (enum input Q)
  intro Y p w a h U E
  apply (VerifierInputStep.valid h E (U.seq (Q.restrict p))).output
  intro y
  have e := VerifierInputField.peek_ok (a y) []
  rw [List.append_nil] at e
  simp only [e]

end OwfCommit.GateStreamCodeDictionary
