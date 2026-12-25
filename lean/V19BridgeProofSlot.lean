import V19BridgeProofMotor
import V19GuardProofWire

/-! Compute full and recorded opening labels, with explicit behavior on absent edges. -/
namespace OwfCommit.V19BridgeProofSlot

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
open V19RoutineProofTrace (record)
open V19FiniteGateSet
open V19GateStream (rawStep encodeStep)
open V19DecodeProofWalk (Steps)
open V19DecodeProofList (Commands)
open V19RoutineProofList (concatenate)
open V19OpeningNativeControl (enableWire scratchWire dataWire)
open V19RoutineProofPredicate (Checks natEq natLt iteWord branch transfer)
open V19RoutineProofEqual (words)
open V19HonestProofBits (both neg)
open V19HonestProofCases (Bit)
open V19LastProofArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open MatrixGuess
open HamiltonianProtocol
open ArgumentReduction (GraphInstance)
open V19GuardProofBasic (pos pos_edge edge_pos)
open V19QueryProofBinary (count)
open private OwfCommit.V19NPLocalOpening.decodeFull from V19NPLocalOpening
local notation "decoded" => OwfCommit.V19NPLocalOpening.decodeFull

def slot (G : GraphInstance) (m : Word) (s : ℕ) : Bool :=
  ((edgeOrder G.vertices)[s]?.map
    (relabelGraph (decoded G.vertices m).π G.graph)).getD false

variable {X : Type} {r v k : X → ℕ} {u w : X → Word} {G : X → GraphInstance}

theorem read (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => V19BootProofRow.vector (G i)))
    (M : Computes r u w) (K : Computes r u (digits k)) :
    Bit r u (fun i => slot (G i) (w i) (k i)) := by
  apply branch input (natLt input K (count input H))
  · let Y := {i // k i < entries (G i).vertices}
    let f : Y → X := Subtype.val
    have R := V19GuardProofWire.edgeFull (G := fun i : Y => (G i.val).graph)
      (i := fun i => ⟨k i.val,i.property⟩) (input.restrict f) (H.restrict f)
      (V.restrict f) (M.restrict f) (K.restrict f)
    apply R.1.output
    intro i
    have h : k i.val < (edgeOrder (G i.val).vertices).length := i.property
    simp only [slot,List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
    rfl
  · let g : {i // ¬ k i < entries (G i).vertices} → X := Subtype.val
    apply (literal (input.restrict g) [false]).output
    intro i
    have h : (edgeOrder (G i.val).vertices).length ≤ k i.val := Nat.le_of_not_lt i.property
    simp [slot,List.getElem?_eq_none h]

theorem readAll (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => V19BootProofRow.vector (G i)))
    (M : Computes r u w) (D : Computes r u (digits v)) :
    Computes r u (fun i => List.ofFn (fun j : Fin (v i) => slot (G i) (w i) j.val)) := by
  apply bits input D
  have K := room input D
  let σ : Range v → X := fun i => i.1
  exact read (G := fun i : Range v => G i.1) K (lift input D H)
    ((V19RoutineProofPair.tail K).seq (V.restrict σ))
    ((V19RoutineProofPair.tail K).seq (M.restrict σ)) (V19CircuitProofTable.index input D)

theorem index {h s : ℕ} {e : Edge h} (eq : (edgeOrder h)[s]? = some e) :
    s = (pos e).val := by
  obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp eq
  exact congrArg Fin.val (pos_edge (⟨s,m⟩ : Fin (entries h))).symm

variable {e : ∀ i, Edge (G i).vertices} {t : X → Word}

theorem full (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => V19BootProofRow.vector (G i)))
    (M : Computes r u w) (K : Computes r u (digits fun i => (pos (e i)).val)) :
    Bit r u (fun i => relabelGraph (decoded (G i).vertices (w i)).π (G i).graph (e i)) ∧
    Computes r u (fun i => (decoded (G i).vertices (w i)).witness (e i)) := by
  have U := V19GuardProofWire.edgeFull (G := fun i => (G i).graph) (i := fun i => pos (e i))
    input H V M K
  simpa only [edge_pos] using U

open RecordedConflict (cycleFromWire)

theorem recorded (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => V19BootProofRow.vector (G i)))
    (M : Computes r u w) (U : Computes r u t)
    (K : Computes r u (digits fun i => (pos (e i)).val)) :
    Computes r u (fun i =>
      let y := cycleFromWire (G i).vertices (t i)
      decide (e i ∈ y.cycle) :: (if h : e i ∈ y.cycle then y.witness ⟨e i,h⟩
        else (decoded (G i).vertices (w i)).witness (e i))) := by
  have B := (full (e := e) input H V M K).2
  have E := V19GuardProofWire.edgeCycle (i := fun i => pos (e i)) input H U K
  simp only [edge_pos] at E
  apply (cat input E.1 (iteWord input E.1 E.2 B)).output
  intro i
  by_cases a : e i ∈ (cycleFromWire (G i).vertices (t i)).cycle <;> simp [a]

end
end OwfCommit.V19BridgeProofSlot
