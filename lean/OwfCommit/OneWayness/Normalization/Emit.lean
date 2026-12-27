import OwfCommit.OneWayness.Normalization.Basis
import OwfCommit.Protocol.HonestImplementation.Bits

/-! Serialize the exact basis preparation and readout program with a single finite transducer. -/
namespace OwfCommit.NormalizationEmit

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open FairTapeMachine (WidthCode WidthProgram Code original append_cells)
open GateArithmeticTable (room lift source extended)
open GateArithmeticPacket (cat)
open UniformWordMachine (Machine Result)
open HonestImplementationBits (len width)
open UniformInverter (backend inputWord QuantumCode ClassicalCode)
open PooledInverterSynthesis (Polynomial)
open NormalizationBasis (block switches tagged)
open FiniteGateSet RewindCompilerBits
open GateStream (unary)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r n : X → ℕ} {u : X → Word} {x : ∀ a, Bits (n a)}

def gate (i : ℕ) (b : Bool) : Word := if b then packet false (.x i) else []

theorem encoding {q : ℕ} (b : Bits q) :
    GateStream.encode (block b) =
      unary q ++ (List.finRange q).flatMap (fun i => gate i.val (b i)) ++ [false,false,false] := by
  have one (i : Fin q) :
      (((if b i then [stepOf (.x i) false] else []).map GateStream.rawStep).flatMap
        (fun r => true :: GateStream.encodeStep r)) = gate i.val (b i) := by
    cases b i <;> simp [gate,packet,GateStream.rawStep,stepOf,Local.raw]
  simp only [GateStream.encode,GateStream.encodeRaw,GateStream.Block.raw,block,
    encode_flat,switches,List.map_flatMap,List.flatMap_assoc,one,
    List.map_nil,List.flatMap_nil,List.append_assoc,List.cons_append,List.nil_append]

theorem prepare (input : Fits r u) (V : Computes r u (fun a => List.ofFn (x a))) :
    Computes r u (fun a => GateStream.encode (block (x a))) := by
  have N := width input V
  let p := fun i : Range n => i.1
  have h := room input N
  have I := GateArithmeticTable.index input N
  have B := readBit (v := fun i => x (p i)) (i := fun i => i.2) h
    ((WordAlgorithmPair.tail h).seq (V.restrict p)) I
  have G := (GateArithmeticPacket.xGate h I) false
  have T := table (f := fun a j => gate j.val (x a j)) input N
    (byBit h B (G.output (fun i => single ..)) (literal h []))
  exact (cat input (cat input (GateArithmeticPacket.addr input N) T)
    (literal input [false,false,false])).output (fun _ => (encoding _).symm)

theorem marked (input : Fits r u) (V : Computes r u (fun a => List.ofFn (x a))) :
    Computes r u (fun a => GateStream.encode (block (tagged (x a)))) := by
  apply prepare input
  apply (cat input (literal input [true]) V).output
  intro a
  simp [List.ofFn_succ,tagged]

end OwfCommit.NormalizationEmit
