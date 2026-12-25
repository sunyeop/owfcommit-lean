import V19GuardProofFull
import V19GuardProofCycleLabel

/-! Compute the graph verifier on an arbitrary response, including the fallback on every malformed word. -/
namespace OwfCommit.V19GuardProofWire

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofFlush V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19CircuitProofTable (room lift source extended)
open V19RoutineProofSum (numEq)
open V19CircuitProofPacket (cat)
open V19RoutineProofPredicate (Checks natEq natLt iteWord transfer)
open V19RoutineProofScan (skip scan wrap field prefixLen)
open V19RoutineProofTrace (record)
open V19RoutineProofSequence (Data)
open V19HonestProofCases (Bit byTest)
open V19HonestProofBits (both len neg)
open V19QueryProofBinary (count)
open V19QueryProofEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open V19PublicKey V19IndexedWireHash
open V19FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open V19GuardProofBasic
open V19GuardProofCycle (liftWord)
open V19GuardProofFull (isFull)
open RecordedConflict (cycleFromWire)
open ArgumentReduction (GraphInstance)
open private OwfCommit.V19NPLocalOpening.decodeFull from V19NPLocalOpening

local notation "decoded" => OwfCommit.V19NPLocalOpening.decodeFull

variable {X : Type} {r h n : X → ℕ} {u m : X → Word} {b : X → Bool}
  {i : ∀ x, Fin (entries (h x))}

theorem edgeFull {G : ∀ x, Graph (h x)} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (fun j => G x ((edgeOrder _).get j))))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => relabelGraph (decoded (h x) (m x)).π (G x) ((edgeOrder _).get (i x))) ∧
    Computes r u (fun x => (decoded (h x) (m x)).witness ((edgeOrder _).get (i x))) :=
  V19GuardProofFull.edge (G := G) (i := i) input H V M J

theorem edgeCycle (input : Fits r u) (H : Computes r u (digits h))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Checks r u (fun x => (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle) ∧
    Computes r u (fun x => if z : (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle
      then (cycleFromWire (h x) (m x)).witness ⟨(edgeOrder _).get (i x),z⟩ else []) :=
  V19GuardProofCycleLabel.edge (i := i) input H M J

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (V19FairTapeMachine.original V19UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

local notation "P" => V19PublicTheorem.protocol I.wire f

include hf C W in
theorem full {G : ∀ x, Graph (h x)} {t : ∀ x, Commitments (h x)}
    (input : Fits r u) (N : Computes r u (digits n)) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (fun j => G x ((edgeOrder _).get j))))
    (T : Traces r u t) (M : Computes r u m) :
    Bit r u (fun x => GraphWire.checkWire P (n x) (G x) (t x) false (m x)) := by
  let k := fun x => entries (h x)
  let p := fun i : Range k => i.1
  have K := count input H
  have D := room input K
  have J := V19CircuitProofTable.index input K
  have history := traceAt (t := fun i => t (p i)) (i := fun i => i.2) D (liftWord input K T) J
  obtain ⟨B,U⟩ := edgeFull (G := fun i => G (p i)) (i := fun i => i.2)
    D (lift input K H) (liftWord input K V) (liftWord input K M) J
  have ok := V19HonestProofStop.verify hf C W D (lift input K N) history U B
  have checked := allFin (p := fun x (i : Fin (k x)) =>
      let e := (edgeOrder (h x)).get i
      (P).verify (n x) (t x e) (relabelGraph (decoded (h x) (m x)).π (G x) e)
        ((decoded (h x) (m x)).witness e) = true) input K (V19HonestProofCases.flag ok)
  apply (both input (V19GuardProofFull.parsed input H M) checked).output
  intro x
  exact congrArg (fun z => [z]) (V19GuardProofFull.full_equation P (n x) (G x) (t x) (m x)).symm

include hf C W in
theorem verifier {G : X → GraphInstance} {t : ∀ x, Commitments (G x).vertices}
    (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits fun x => (G x).vertices))
    (V : Computes r u (fun x => List.ofFn (fun j => (G x).graph ((edgeOrder _).get j))))
    (T : Traces r u t) (B : Bit r u b) (M : Computes r u m) :
    Bit r u (fun x => WireSoundness.verifier P (n x) (G x) (t x) (b x) (m x)) := by
  have yes := V19GuardProofCircle.circle hf C W (fun x => (G x).graph) input N H T M
  have no := full (G := fun x => (G x).graph) (t := t) hf C W input N H V T M
  apply (byBit input B yes no).output
  intro x
  cases eq : b x <;> simp only [eq,WireSoundness.verifier,ite_true,ite_false,Bool.false_eq_true]

end OwfCommit.V19GuardProofWire
