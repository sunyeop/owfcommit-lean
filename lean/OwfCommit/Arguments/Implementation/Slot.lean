import OwfCommit.Arguments.Implementation.Motor
import OwfCommit.Arguments.GraphAccess.Wire

/-! Compute full and recorded opening labels, with explicit behavior on absent edges. -/
namespace OwfCommit.ArgumentImplementationSlot

open ClassicalInteraction
open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len)
open WordAlgorithmSum (numEq)
open NPRowCodec (encodeNat encodeTranscript)
open RoundInputCodeBinary (encoded number_of_repr)
open WordAlgorithmScan (wrap project scan)
open GraphWire (frame encodeVector)
open GateArithmeticTable (room lift)
open WordAlgorithmSequence (serial Data)
open WordAlgorithmTrace (record)
open FiniteGateSet
open GateStream (rawStep encodeStep)
open VerifierInputWalk (Steps)
open VerifierInputList (Commands)
open WordAlgorithmList (concatenate)
open OpeningNativeControl (enableWire scratchWire dataWire)
open WordAlgorithmPredicate (Checks natEq natLt iteWord branch transfer)
open WordAlgorithmEqual (words)
open HonestImplementationBits (both neg)
open HonestImplementationCases (Bit)
open TerminalCircuitArm (Coord desc)
open scoped Classical
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

open MatrixGuess
open HamiltonianProtocol
open ArgumentReduction (GraphInstance)
open GraphAccessBasic (pos pos_edge edge_pos)
open VerifierQueryBinary (count)
open private OwfCommit.NPLocalOpening.decodeFull from OwfCommit.Arguments.Provers.LocalOpening
local notation "decoded" => OwfCommit.NPLocalOpening.decodeFull

def slot (G : GraphInstance) (m : Word) (s : ℕ) : Bool :=
  ((edgeOrder G.vertices)[s]?.map
    (relabelGraph (decoded G.vertices m).π G.graph)).getD false

variable {X : Type} {r v k : X → ℕ} {u w : X → Word} {G : X → GraphInstance}

theorem read (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => ProverInitializationRow.vector (G i)))
    (M : Computes r u w) (K : Computes r u (digits k)) :
    Bit r u (fun i => slot (G i) (w i) (k i)) := by
  apply branch input (natLt input K (count input H))
  · let Y := {i // k i < entries (G i).vertices}
    let f : Y → X := Subtype.val
    have R := GraphAccessWire.edgeFull (G := fun i : Y => (G i.val).graph)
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
    (V : Computes r u (fun i => ProverInitializationRow.vector (G i)))
    (M : Computes r u w) (D : Computes r u (digits v)) :
    Computes r u (fun i => List.ofFn (fun j : Fin (v i) => slot (G i) (w i) j.val)) := by
  apply bits input D
  have K := room input D
  let σ : Range v → X := fun i => i.1
  exact read (G := fun i : Range v => G i.1) K (lift input D H)
    ((WordAlgorithmPair.tail K).seq (V.restrict σ))
    ((WordAlgorithmPair.tail K).seq (M.restrict σ)) (GateArithmeticTable.index input D)

theorem index {h s : ℕ} {e : Edge h} (eq : (edgeOrder h)[s]? = some e) :
    s = (pos e).val := by
  obtain ⟨m,rfl⟩ := List.getElem?_eq_some_iff.mp eq
  exact congrArg Fin.val (pos_edge (⟨s,m⟩ : Fin (entries h))).symm

variable {e : ∀ i, Edge (G i).vertices} {t : X → Word}

theorem full (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => ProverInitializationRow.vector (G i)))
    (M : Computes r u w) (K : Computes r u (digits fun i => (pos (e i)).val)) :
    Bit r u (fun i => relabelGraph (decoded (G i).vertices (w i)).π (G i).graph (e i)) ∧
    Computes r u (fun i => (decoded (G i).vertices (w i)).witness (e i)) := by
  have U := GraphAccessWire.edgeFull (G := fun i => (G i).graph) (i := fun i => pos (e i))
    input H V M K
  simpa only [edge_pos] using U

open RecordedConflict (cycleFromWire)

theorem recorded (input : Fits r u)
    (H : Computes r u (digits fun i => (G i).vertices))
    (V : Computes r u (fun i => ProverInitializationRow.vector (G i)))
    (M : Computes r u w) (U : Computes r u t)
    (K : Computes r u (digits fun i => (pos (e i)).val)) :
    Computes r u (fun i =>
      let y := cycleFromWire (G i).vertices (t i)
      decide (e i ∈ y.cycle) :: (if h : e i ∈ y.cycle then y.witness ⟨e i,h⟩
        else (decoded (G i).vertices (w i)).witness (e i))) := by
  have B := (full (e := e) input H V M K).2
  have E := GraphAccessWire.edgeCycle (i := fun i => pos (e i)) input H U K
  simp only [edge_pos] at E
  apply (cat input E.1 (iteWord input E.1 E.2 B)).output
  intro i
  by_cases a : e i ∈ (cycleFromWire (G i).vertices (t i)).cycle <;> simp [a]

end
end OwfCommit.ArgumentImplementationSlot
