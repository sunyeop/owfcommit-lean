import V19BridgeProofBorrow
import V19BridgeProofGrow
import V19ReadProofReverse

/-! The canonical reflection tests every environment wire and the scratch flag for zero. Emit the negative controls, the borrowed toggle and the exact controlled conjugation. -/
namespace OwfCommit.V19BridgeProofExchange

open ClassicalInteraction
open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofFlush V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len)
open V19RoutineProofSum (numEq)
open V19NPRowCodec (encodeNat encodeTranscript)
open V19RoundProofBinary (encoded number_of_repr)
open V19RoutineProofScan (wrap project scan)
open GraphWire (frame encodeVector)
open V19CircuitProofTable (room lift)
open V19RoutineProofSequence (serial Data)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep encodeWord)
open SimulatorCost (Step)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19FiniteFlagPhase V19SZKPhaseToggle
open V19OpeningNativeCanonical (controls spare distinct)
open V19PhaseProofTree (Node)
open V19BridgeProofBorrow (Arguments)
open V19DecodeProofLoad (instructions)
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open private OwfCommit.V19OpeningNativeExchange.negated OwfCommit.V19OpeningNativeExchange.toggles
  from V19OpeningNativeExchange

def node (p e : ℕ) : Node := ⟨p+e+1,p,e,p+e,0⟩

theorem addresses (p e : ℕ) : (controls p e).map Fin.val = (node p e).controls := by
  rw [controls,List.map_cons,List.map_map]
  exact congrArg (List.cons (p+e+1)) (V19PhaseProofTree.addresses p e)

def flips (p e : ℕ) := reversibleWord ((controls p e).map xToggle)

theorem flips_raw (p e : ℕ) : (flips p e).map rawStep =
    ⟨.x (p+e+1),false⟩ :: List.ofFn (fun i : Fin e => ⟨.x (p+i.val),false⟩) := by
  simp only [flips,reversibleWord,controls,List.map_cons,List.map_map,List.ofFn_eq_map]
  rfl

variable {X : Type} {r p e : X → ℕ} {u : X → Word}

theorem negatives (input : Fits r u) (P : Computes r u (digits p)) (E : Computes r u (digits e)) :
    Commands r u (fun x => (flips (p x) (e x)).map rawStep) := by
  have h := room input E
  have head := V19SelectProofCommands.x input (f := fun _ => false) (literal input [false])
    (plus input (plus input P E) (number input 1))
  have index := plus h (lift input E P) (V19CircuitProofTable.index input E)
  have v := V19SelectProofCommands.x h (f := fun _ => false) (literal h [false]) index
  have tail := V19RoutineProofData.vector (e := fun _ => encodeStep)
    (b := fun x (i : Fin (e x)) => (⟨.x (p x+i.val),false⟩ : RawStep)) input E v
  exact (V19SelectProofCommands.cons input head tail).output fun _ =>
    congrArg (serial encodeStep) (flips_raw ..).symm

theorem exchange (positive : ∀ x, 0 < p x) (input : Fits r u)
    (P : Computes r u (digits p)) (E : Computes r u (digits e)) :
    Commands r u (fun x => (V19OpeningNativeExchange.word (controls (p x) (e x)) (fun _ => false)
      (enableWire (p x+e x)) (spare (e x) (positive x)) (distinct (e x) (positive x))).map rawStep) := by
  have base := plus input P E
  have Q := plus input base (number input 2)
  have args : Arguments r u (fun x => node (p x) (e x)) :=
    ⟨plus input base (number input 1),P,E,base,number input 0⟩
  have mid := V19BridgeProofBorrow.generate (fun x => controls (p x) (e x))
    (fun x => enableWire (p x+e x)) (fun x => spare (e x) (positive x))
    (fun x => distinct (e x) (positive x)) input Q args
    (by intro x; simp [Node.Fits,node])
    (fun _ => addresses ..) (fun _ => rfl) (fun _ => rfl)
  have neg := negatives input P E
  apply (concatenate input (concatenate input neg mid) neg).output
  intro x
  simp only [V19OpeningNativeExchange.word,OwfCommit.V19OpeningNativeExchange.toggles,
    OwfCommit.V19OpeningNativeExchange.negated,Bool.not_false,List.filter_true,flips,
    reversibleWord,List.map_append]

theorem canonical (W : ∀ x, V19SharedOpening.Word (2^p x) (2^p x))
    (positive : ∀ x, 0 < p x) (input : Fits r u) (P : Computes r u (digits p))
    (E : Computes r u (digits fun x => (W x).env))
    (V : Commands r u (fun x => instructions (W x))) :
    Commands r u (fun x => (V19OpeningNativeCanonical.word (positive x) (W x)).map rawStep) := by
  have fwd := V19BridgeProofGrow.call W input P E V
  have rev := V19ReadProofReverse.inverse input fwd
  have mid := exchange positive input P E
  apply (concatenate input (concatenate input rev mid) fwd).output
  intro x
  simp only [V19OpeningNativeCanonical.word,V19OpeningNativeExchange.reflection,
    List.map_append,V19ReadProofReverse.inverse_map]

end OwfCommit.V19BridgeProofExchange
