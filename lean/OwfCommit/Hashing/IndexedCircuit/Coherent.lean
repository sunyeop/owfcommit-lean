import OwfCommit.Hashing.IndexedCircuit.Machine
import OwfCommit.Circuits.Arithmetic.Xor

/-! A single clocked circuit family for all framed inputs. The computed string is the honest wire digest. -/
namespace OwfCommit.IndexedHashCircuitCoherent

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
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {F : NativeTargetHash.Family} {I : Index F} (C : Code I)

def inputWidth (I : Index F) (n : ℕ) :=
  n + ((I.wire.width n+1) + ((I.wire.width n+1) + (F.width n+1)+1) + 1)

theorem framed (n : ℕ) (key data : Word) :
    (query (clipped I n key data)).length ≤ inputWidth I n := by
  simp only [inputWidth,query,clipped,pack_len,joinedLen,List.length_take]
  omega

include C in
theorem sizes {X : Type} {r n : X → ℕ} {u : X → Word} (input : Fits r u)
    (N : Computes r u (digits n)) :
    Computes r u (digits fun x => inputWidth I (n x)) ∧
    Computes r u (digits fun x => F.outputWidth (n x)) := by
  obtain ⟨key,data,out⟩ := IndexedHashCircuitEval.widths C input N
  have o := number input 1
  have k := plus input key o
  have d := plus input data o
  exact ⟨plus input N (plus input (plus input k (plus input (plus input k d) o)) o),out⟩

def value (I : Index F) (n : ℕ) (key data : Word) : Bits (F.outputWidth n) :=
  sized (I.wire.target n key data) (I.wire.target_length ..)

theorem value_eq (n : ℕ) (key data : Word) :
    List.ofFn (value I n key data) = IndexedWireHash.run C n key data := by
  rw [run_eq]
  exact of_sized _ _

def Correct (I : Index F) (M : Machine) :=
  ∀ n key data, Outputs M n (query (clipped I n key data)) (I.wire.target n key data)

include C in
theorem exists_correct : ∃ M, Correct I M := bounded_hash C

abbrev wires (I : Index F) (M : Machine) (n : ℕ) :=
  qubits M.program (inputWidth I n) (M.fuel n) (F.outputWidth n)

def circuit (I : Index F) (M : Machine) (n : ℕ) :=
  compile M.program (inputWidth I n) (M.fuel n) (F.outputWidth n)

def frame (I : Index F) (M : Machine) (n : ℕ) (key data : Word) (z : Bits (F.outputWidth n)) :
    Bits (wires I M n) := registers M.program (inputWidth I n) (M.fuel n) (F.outputWidth n)
      (query (clipped I n key data)) z

theorem clean {M : Machine} (ok : Correct I M) (n ref : ℕ)
    (key data : Word) (z : Bits (F.outputWidth n)) (a : Bits (wires I M n)) (u v : Fin (2^ref)) :
    let q := wires I M n
    SimulatorCost.run (CHVStartupWirePadding.padWord ref (circuit I M n))
        (CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (CHVStartupWirePadding.pairBasis q ref (basis q (frame I M n key data z),v)) =
      if u = v then if a = frame I M n key data (fun j => xor (z j) (value I n key data j))
        then 1 else 0 else 0 := by
  obtain ⟨out,h,e⟩ := ok n key data
  have len := (congrArg List.length e).trans (I.wire.target_length n key data)
  have answer : ReversibleOWFReadout.evalResult (F.outputWidth n)
      (M.run n (query (clipped I n key data))) = value I n key data := by
    rw [h,ReversibleOWFReadout.evalResult,dite_eq_left len]
    unfold value
    funext j
    simp [sized,e]
  dsimp only [circuit,frame]
  rw [GateArithmeticXor.run_reference_entry _ _ _ _ ref _ (framed n key data)]
  unfold Machine.run at answer
  rw [answer]

include C in
theorem polynomial (M : Machine) : Poly id (wires I M) ∧
    Poly id (fun n => (circuit I M n).length) := by
  have room : Fits id (digits id) := fit.mpr (self _)
  obtain ⟨i,o⟩ := sizes C room (identity _ _)
  exact resources M.program (WordAlgorithmJoin.size room i) ((self id).fuel M)
    (WordAlgorithmJoin.size room o)

open NativeTargetHash ShiftedTargetHash

include C in
/-- The chronological digest row, including failure to parse the public header. -/
theorem honest {d : ℕ → ℕ} (f : FunctionFamily d) (n : ℕ) {r₁ r₂ sender receiver : ℕ}
    (T : TreeCode ((ProtocolGrid.schedule I.wire f).primitives n) ((ProtocolGrid.schedule I.wire f).inputPred n)
      r₁ r₂ sender receiver)
    (b : Bool) (t : Transcript) (slot : t.length = r₁+1)
    (s : Bits (((ProtocolGrid.schedule I.wire f).setup n).senderCoins sender)) :
    ((ProtocolGrid.schedule I.wire f).setup n).sendWire T b s t =
      ((((ProtocolGrid.schedule I.wire f).setup n).maskKey (r₁ := r₁) t).map
        (fun header => List.ofFn (value I n (List.ofFn header.2)
          (List.ofFn (((ProtocolGrid.schedule I.wire f).setup n).sigma s))))).getD [] := by
  rw [IndexedWireHash.digest_row C f n T b t slot s]
  simp only [value_eq C]

end OwfCommit.IndexedHashCircuitCoherent
