import V19PadProofBasis
import V19HonestProofBits

/-! Serialize the exact basis preparation and readout program with a single finite transducer. -/
namespace OwfCommit.V19PadProofEmit

open V19StackProofCode V19StackProofUnary V19StackProofCompose
open V19RoutineProofCalc V19RoutineProofGrowth V19RoutineProofRelease
open V19RoutineProofJoin V19RoutineProofMul V19RoutineProofSub V19RoutineProofChoose
open V19RoutineProofLoop V19RoutineProofPair V19RoutineProofSlice V19RoutineProofCompare
open V19RoutineProofTable V19RoutineProofBit
open V19FairTapeMachine (WidthCode WidthProgram Code original append_cells)
open V19CircuitProofTable (room lift source extended)
open V19CircuitProofPacket (cat)
open V19UniformWordMachine (Machine Result)
open V19HonestProofBits (len width)
open V19UniformInverter (backend inputWord QuantumCode ClassicalCode)
open V19PooledInverterSynthesis (Polynomial)
open V19PadProofBasis (block switches tagged)
open V19FiniteGateSet V19PhaseProofBits
open V19GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {x : ∀ a, Bits (n a)}

def gate (i : ℕ) (b : Bool) : Word := if b then packet false (.x i) else []

theorem encoding {q : ℕ} (b : Bits q) :
    V19GateStream.encode (block b) =
      unary q ++ (List.finRange q).flatMap (fun i => gate i.val (b i)) ++ [false,false,false] := by
  have one (i : Fin q) :
      (((if b i then [stepOf (.x i) false] else []).map V19GateStream.rawStep).flatMap
        (fun r => true :: V19GateStream.encodeStep r)) = gate i.val (b i) := by
    cases b i <;> simp [gate,packet,V19GateStream.rawStep,stepOf,Local.raw]
  simp only [V19GateStream.encode,V19GateStream.encodeRaw,V19GateStream.Block.raw,block,
    encode_flat,switches,List.map_flatMap,List.flatMap_assoc,one,
    List.map_nil,List.flatMap_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem prepare (input : Fits r u) (V : Computes r u (fun a => List.ofFn (x a))) :
    Computes r u (fun a => V19GateStream.encode (block (x a))) := by
  have N := width input V
  let p := fun i : Range n => i.1
  have h := room input N
  have I := V19CircuitProofTable.index input N
  have B := readBit (v := fun i => x (p i)) (i := fun i => i.2) h
    ((V19RoutineProofPair.tail h).seq (V.restrict p)) I
  have G := (V19CircuitProofPacket.xGate h I) false
  have T := table (f := fun a j => gate j.val (x a j)) input N
    (byBit h B (G.output (fun i => single ..)) (literal h []))
  exact (cat input (cat input (V19CircuitProofPacket.addr input N) T)
    (literal input [false,false,false])).output (fun _ => (encoding _).symm)

theorem marked (input : Fits r u) (V : Computes r u (fun a => List.ofFn (x a))) :
    Computes r u (fun a => V19GateStream.encode (block (tagged (x a)))) := by
  apply prepare input
  apply (cat input (literal input [true]) V).output
  intro a
  simp [List.ofFn_succ,tagged]

end OwfCommit.V19PadProofEmit
