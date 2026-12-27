import OwfCommit.Circuits.Arithmetic.Emit
import OwfCommit.Hashing.IndexedCircuit.Coherent

/-! Finite generation and exact clean action of the indexed target hash, assuming only its base evaluator and width codes. -/
namespace OwfCommit.IndexedHashCircuitEndpoint

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmGrowth WordAlgorithmFlush WordAlgorithmRelease
open WordAlgorithmJoin WordAlgorithmMul WordAlgorithmSub WordAlgorithmChoose
open WordAlgorithmLoop WordAlgorithmPair WordAlgorithmSlice WordAlgorithmCompare
open WordAlgorithmTable WordAlgorithmBit
open PublicHashKey IndexedWireHash
open FairTapeMachine (WidthCode WidthProgram)
open GateStream (unary)
open IndexedHashCircuitMachine IndexedHashCircuitValid TwoPhaseCommitment InteractiveHashing
open GateArithmeticXor UniformWordMachine
open SimulatorCost FiniteGateSet
open IndexedHashCircuitCoherent GateArithmeticEmit
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {F : NativeTargetHash.Family} {I : Index F} (C : Code I)

def block (I : Index F) (M : Machine) (n : ℕ) : GateStream.Block :=
  ⟨wires I M n,circuit I M n,[],[]⟩

include C in
theorem generate {X : Type} {r n : X → ℕ} {u : X → Word}
    (input : Fits r u) (N : Computes r u (digits n)) (M : Machine) :
    Computes r u (fun x => GateStream.encode (block I M (n x))) := by
  obtain ⟨i,o⟩ := sizes C input N
  exact GateArithmeticEmit.framed input M.program i (clock input N M) o

def Generates (I : Index F) (M G : Machine) : Prop :=
  ∀ n, Outputs G n (ones n) (GateStream.encode (block I M n))

include C in
theorem uniform : ∃ M G, Correct I M ∧ Generates I M G ∧
    Poly id (wires I M) ∧ Poly id (fun n => (circuit I M n).length) := by
  have h : Fits id (digits id) := fit.mpr (self _)
  obtain ⟨M,ok⟩ := exists_correct C
  obtain ⟨G,g⟩ := release h (generate C h (identity _ _) M)
  exact ⟨M,G,ok,g,polynomial C M⟩

theorem decoded {M G : Machine} (gen : Generates I M G) (n : ℕ) :
    ∃ out, G.run n (ones n) = some out ∧
      GateStream.decode out.output = some (block I M n) := by
  obtain ⟨out,e,v⟩ := gen n
  exact ⟨out,e,by rw [v,GateStream.decode_encode]⟩

include C in
/-- Both machines and their clocks are chosen before the security parameter and the input. -/
theorem coherent :
    ∃ M G, Generates I M G ∧
      ∀ n ref key data (z : Bits (F.outputWidth n)) (a : Bits (wires I M n)) (u v : Fin (2^ref)),
        let q := wires I M n
        SimulatorCost.run (CHVStartupWirePadding.padWord ref (block I M n).forward)
          (CHVStartupWirePadding.pairBasis q ref (basis q a,u))
          (CHVStartupWirePadding.pairBasis q ref (basis q (frame I M n key data z),v)) =
          if u = v then if a = frame I M n key data (fun j => xor (z j) (value I n key data j))
            then 1 else 0 else 0 := by
  obtain ⟨M,G,ok,gen,_⟩ := uniform C
  exact ⟨M,G,gen,clean ok⟩

end OwfCommit.IndexedHashCircuitEndpoint
