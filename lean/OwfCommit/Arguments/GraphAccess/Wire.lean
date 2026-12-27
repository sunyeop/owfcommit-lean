import OwfCommit.Arguments.GraphAccess.Full
import OwfCommit.Arguments.GraphAccess.CycleLabel

/-! Compute the graph verifier on an arbitrary response, including the fallback on every malformed word. -/
namespace OwfCommit.GraphAccessWire

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open GateArithmeticTable (room lift source extended)
open WordAlgorithmSum (numEq)
open GateArithmeticPacket (cat)
open WordAlgorithmPredicate (Checks natEq natLt iteWord transfer)
open WordAlgorithmScan (skip scan wrap field prefixLen)
open WordAlgorithmTrace (record)
open WordAlgorithmSequence (Data)
open HonestImplementationCases (Bit byTest)
open HonestImplementationBits (both len neg)
open VerifierQueryBinary (count)
open VerifierQueryEdge (endpoints Permutation)
open HamiltonianProtocol MatrixGuess
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode)
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2700
set_option backward.isDefEq.respectTransparency false

open GraphAccessBasic
open GraphAccessCycle (liftWord)
open GraphAccessFull (isFull)
open RecordedConflict (cycleFromWire)
open ArgumentReduction (GraphInstance)
open private OwfCommit.NPLocalOpening.decodeFull from OwfCommit.Arguments.Provers.LocalOpening

local notation "decoded" => OwfCommit.NPLocalOpening.decodeFull

variable {X : Type} {r h n : X → ℕ} {u m : X → Word} {b : X → Bool}
  {i : ∀ x, Fin (entries (h x))}

theorem edgeFull {G : ∀ x, Graph (h x)} (input : Fits r u) (H : Computes r u (digits h))
    (V : Computes r u (fun x => List.ofFn (fun j => G x ((edgeOrder _).get j))))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Bit r u (fun x => relabelGraph (decoded (h x) (m x)).π (G x) ((edgeOrder _).get (i x))) ∧
    Computes r u (fun x => (decoded (h x) (m x)).witness ((edgeOrder _).get (i x))) :=
  GraphAccessFull.edge (G := G) (i := i) input H V M J

theorem edgeCycle (input : Fits r u) (H : Computes r u (digits h))
    (M : Computes r u m) (J : Computes r u (digits fun x => (i x).val)) :
    Checks r u (fun x => (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle) ∧
    Computes r u (fun x => if z : (edgeOrder _).get (i x) ∈ (cycleFromWire (h x) (m x)).cycle
      then (cycleFromWire (h x) (m x)).witness ⟨(edgeOrder _).get (i x),z⟩ else []) :=
  GraphAccessCycleLabel.edge (i := i) input H M J

variable {d : ℕ → ℕ} {F : NativeTargetHash.Family} {I : Index F} {f : FunctionFamily d}
  (hf : IsPostQuantumOWF (FairTapeMachine.original UniformInverter.backend d) f)
  (C : Code I) (W : WidthCode d)

local notation "P" => PublicTheorem.protocol I.wire f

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
  have J := GateArithmeticTable.index input K
  have history := traceAt (t := fun i => t (p i)) (i := fun i => i.2) D (liftWord input K T) J
  obtain ⟨B,U⟩ := edgeFull (G := fun i => G (p i)) (i := fun i => i.2)
    D (lift input K H) (liftWord input K V) (liftWord input K M) J
  have ok := HonestImplementationStop.verify hf C W D (lift input K N) history U B
  have checked := allFin (p := fun x (i : Fin (k x)) =>
      let e := (edgeOrder (h x)).get i
      (P).verify (n x) (t x e) (relabelGraph (decoded (h x) (m x)).π (G x) e)
        ((decoded (h x) (m x)).witness e) = true) input K (HonestImplementationCases.flag ok)
  apply (both input (GraphAccessFull.parsed input H M) checked).output
  intro x
  exact congrArg (fun z => [z]) (GraphAccessFull.full_equation P (n x) (G x) (t x) (m x)).symm

include hf C W in
theorem verifier {G : X → GraphInstance} {t : ∀ x, Commitments (G x).vertices}
    (input : Fits r u) (N : Computes r u (digits n))
    (H : Computes r u (digits fun x => (G x).vertices))
    (V : Computes r u (fun x => List.ofFn (fun j => (G x).graph ((edgeOrder _).get j))))
    (T : Traces r u t) (B : Bit r u b) (M : Computes r u m) :
    Bit r u (fun x => WireSoundness.verifier P (n x) (G x) (t x) (b x) (m x)) := by
  have yes := GraphAccessCircle.circle hf C W (fun x => (G x).graph) input N H T M
  have no := full (G := fun x => (G x).graph) (t := t) hf C W input N H V T M
  apply (byBit input B yes no).output
  intro x
  cases eq : b x <;> simp only [eq,WireSoundness.verifier,ite_true,ite_false,Bool.false_eq_true]

end OwfCommit.GraphAccessWire
