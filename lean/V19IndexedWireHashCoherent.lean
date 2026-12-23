import V19IndexedWireHash
import V19InputSizedController

/-! Coherent execution of each finite indexed hash evaluation used by the
wire hash composition. The per-block query contains the original index and
the shifted block. -/
namespace OwfCommit.V19IndexedWireHash

open NativeTargetHash V19PublicKey ClassicalInteraction V19UniformWordMachine
open V19ReversibleTransducer V19ReversibleTransducerIO V19FiniteGateSet
open V19InputSizedController (queryPrefix)
open scoped BigOperators

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {F : Family} {I : Index F} (C : Code I)

def blockWord (n : ℕ) := V19InputSizedController.word C.base n

theorem readBlock (n : ℕ) (index : Bits (I.length n)) (x : Bits (F.input n)) :
    ∃ out, V19InputSizedController.read C.base n (baseQuery n index x) = some out ∧
      out.output = List.ofFn (F.hash n (I.index n index) x) := by
  rw [V19InputSizedController.read_eq]
  exact C.computes n index x

/-- The coherent transducer adds its actual result to the target and
restores the bounded query register. The result's emitted bytes are the
required base hash, simultaneously on every supplied history. -/
theorem shifted_coherent {S : Type*} [Fintype S] (n ref : ℕ)
    (index : S → Bits (I.length n)) (x shift : S → Bits (F.input n))
    (target : S → Bits (resultWidth (C.base.fuel n+C.base.fuel n)))
    (reference : S → Fin (2^ref)) (amplitude : S → ℂ)
    (a : Bits (qubits C.base.program (C.base.fuel n) (C.base.fuel n))) (u : Fin (2^ref)) :
    let t := C.base.fuel n
    let q := qubits C.base.program t t
    let query s := baseQuery n (index s) (ShiftedTargetHash.shift (x s) (shift s))
    ∃ result : S → Result,
      (∀ s, (result s).output = List.ofFn (F.hash n (I.index n (index s)) (ShiftedTargetHash.shift (x s) (shift s)))) ∧
      (∑ s, SimulatorCost.run (V19CHVStartupWirePadding.padWord ref (blockWord C n))
        (V19CHVStartupWirePadding.pairBasis q ref (basis q a,u))
        (V19CHVStartupWirePadding.pairBasis q ref
          (basis q (registers C.base.program t t (queryPrefix C.base n (query s)) (target s)),reference s)) * amplitude s) =
      ∑ s, if u = reference s ∧ a = registers C.base.program t t (queryPrefix C.base n (query s))
          (fun j => xor (target s j) (resultCode (t+t) (some (result s)) j)) then amplitude s else 0 := by
  classical
  dsimp only
  let query (s : S) := baseQuery n (index s) (ShiftedTargetHash.shift (x s) (shift s))
  choose result ran output using fun s : S => C.computes n (index s) (ShiftedTargetHash.shift (x s) (shift s))
  have executed (s : S) : C.base.run n (query s) = some (result s) := ran s
  refine ⟨result,output,?_⟩
  simpa only [blockWord,executed] using
    V19InputSizedController.coherent C.base n ref query target reference amplitude a u

theorem block_resources : ∃ c k : ℕ, ∀ n,
    qubits C.base.program (C.base.fuel n) (C.base.fuel n) + (blockWord C n).length ≤ c*(n+1)^k :=
  V19InputSizedController.resources C.base

/-- One coherent table invocation per block has polynomial aggregate
workspace and gate count, even if allocated in disjoint work banks. -/
theorem batch_resources : ∃ c k : ℕ, ∀ n,
    F.copies n * (qubits C.base.program (C.base.fuel n) (C.base.fuel n) + (blockWord C n).length) ≤ c*(n+1)^k := by
  obtain ⟨c,k,bound⟩ := block_resources C
  refine ⟨c,k+1,fun n => ?_⟩
  calc
    _ ≤ (n+1)*(c*(n+1)^k) := Nat.mul_le_mul (copyLimit F n) (bound n)
    _ = _ := by rw [pow_succ]; ring

end OwfCommit.V19IndexedWireHash
