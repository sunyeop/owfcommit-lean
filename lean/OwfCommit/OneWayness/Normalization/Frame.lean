import OwfCommit.OneWayness.Normalization.Input
import OwfCommit.Machines.WordAlgorithms.Scan

/-! Frame the raw evaluator output in a field whose size depends only on the public clock. Recovering the raw string does not use the original output width. -/
namespace OwfCommit.NormalizationFrame

open StackProgramCode StackProgramUnary StackProgramCompose
open WordAlgorithmCalc WordAlgorithmFlush WordAlgorithmGrowth WordAlgorithmRelease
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
open NormalizationInput
open HonestImplementationClassical (returned result)
open IndexedHashCircuitValid (sized of_sized)
open GraphWire (frame parseFrame)
open PaddedFairTape (cap controller cap_poly)
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

def extent (M : Machine) := cap (2*M.coefficient+1) M.degree

def control (M : Machine) : WidthCode (extent M) := controller _ _

theorem polynomial (M : Machine) : Polynomial (extent M) := cap_poly _ _

theorem roomFor (M : Machine) (n : ℕ) : 2*M.fuel n + 1 ≤ extent M n := by
  change 2*(M.coefficient*(n+1)^M.degree)+1 ≤ (2*M.coefficient+1)*(n+1)^M.degree
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _

def field (m : ℕ) (z : Word) : Word :=
  let raw := (frame z).take m
  raw ++ List.replicate (m-raw.length) false

theorem field_len (m : ℕ) (z : Word) : (field m z).length = m := by
  simp only [field,List.length_append,List.length_replicate,List.length_take]
  omega

def storeWord (m : ℕ) (z : Word) := sized (field m z) (field_len m z)

theorem recover {m : ℕ} {z : Word} (h : (frame z).length ≤ m) :
    (parseFrame (List.ofFn (storeWord m z))).map Prod.fst = some z := by
  rw [storeWord,of_sized]
  simp only [field,List.take_of_length_le h,GraphWire.parseFrame_append,Option.map_some]

variable {d : ℕ → ℕ} (C : ClassicalCode d)

def family : FunctionFamily (extent C.machine) :=
  fun n x => storeWord (extent C.machine n) (returned C n x)

def translate : Transform d (extent C.machine) :=
  fun n y => storeWord (extent C.machine n) (List.ofFn y)

theorem fits (n : ℕ) (x : Bits n) : (frame (returned C n x)).length ≤ extent C.machine n := by
  have len : (returned C n x).length ≤ C.machine.fuel n := by
    unfold returned
    cases h : C.machine.run n (inputWord n x) with
    | none => exact Nat.zero_le _
    | some a =>
      have b := C.machine.run_bounds h
      exact b.1.trans b.2
  rw [GraphWire.frame_length]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 len) 1).trans (roomFor ..)

theorem refines {n : ℕ} {x y : Bits n} (eq : family C n x = family C n y) :
    C.eval n x = C.eval n y := by
  have h := congrArg (fun b => (parseFrame (List.ofFn b)).map Prod.fst) eq
  change (parseFrame (List.ofFn (storeWord _ (returned C n x)))).map Prod.fst =
    (parseFrame (List.ofFn (storeWord _ (returned C n y)))).map Prod.fst at h
  rw [recover (fits C n x),recover (fits C n y),Option.some.injEq] at h
  apply List.ofFn_injective
  rw [result,result,h]

theorem agrees (n : ℕ) (x : Bits n) (ok : C.eval n x ≠ fun _ => false) :
    family C n x = translate C n (C.eval n x) := by
  have eq := result C n x
  split at eq
  · rw [family,translate,eq]
  · apply False.elim
    apply ok
    apply List.ofFn_injective
    simpa using eq

end OwfCommit.NormalizationFrame
