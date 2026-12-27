import OwfCommit.Circuits.Control.DeferUniform
import OwfCommit.Circuits.GateLists.GatesUniform
import OwfCommit.Circuits.Uniform.Network

/-!
# Uniform control of both the quantum call and its classical observer

The source observer gets the public query and the history with no work
bits. Compilation removes the two trailing scratch bits before running
this observer. The target uses the ordinary gate parser. Its classical
NAND arrays and quantum layout have a worst-case public polynomial bound.
-/
namespace OwfCommit.CircuitDefer

open StackProgramCode (Word)
open StackProgramCompose (Outputs)
open WordAlgorithmCalc WordAlgorithmGrowth
open WordAlgorithmJoin (digits number plus size)
open WordAlgorithmFlush (fits_of_computes)
open WordAlgorithmBit (byBit)
open WordAlgorithmSum (numEq)
open UniformWordMachine (Machine)
open CircuitModel (Interface Network machine)
open SharedOpeningProgram (Hardware guarded)
open CircuitSimulatorMask (Access access_of_commands)
open CircuitGates (Circuit)
open GateStream (encode decode_size decode_encode)

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {X : Type} {r q s : X → ℕ} {u : X → Word}
    {A : ∀ x, Program (q x) (s x)} {out : ∀ x, Bits (s x) → Word}

private theorem count_op {a : ∀ x, Op (q x) (s x)} (h : Fits r u)
    (D : Given r u (fun x => describe (a x))) :
    Computes r u (digits fun x => (a x).cost) := by
  apply (byBit h D.quantum (WordAlgorithmSequence.count h D.code) (number h 1)).output
  intro x
  simp only [digits]
  cases a x with
  | gates c w => cases c <;> simp [describe,Op.cost]
  | save j src => cases src <;> rfl

theorem Uniform.src_cost (U : Uniform r u A) (h : Fits r u) :
    Computes r u (digits fun x => cost (A x)) := by
  have C := count_op (a := fun i => (A i.1).get i.2) (GateArithmeticTable.room h U.count) U.slot
  apply numEq (WordAlgorithmSum.sum h U.count (f := fun x i => ((A x).get i).cost) C)
  intro x
  change (∑ i : Fin (A x).length, ((A x).get i).cost) = ((A x).map Op.cost).sum
  rw [← List.sum_ofFn]
  change (List.ofFn (Op.cost ∘ (A x).get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

/-- One uniform enable test for every possible physical location. -/
theorem Uniform.access (U : Uniform r u A) (h : Fits r u) (t : X → ℕ) :
    Access r u (fun x => circuit (A x) (t x)) :=
  access_of_commands (w := fun x => compile (A x)) t (U.forward h)

/-- Count all disabled locations as well as active gates in the
source-width array. A public padded layout is supplied below. -/
theorem Uniform.array_poly (U : Uniform r u A) (h : Fits r u) :
    Poly r (fun x => (circuit (A x) (66 * cost (A x))).size) := by
  have Q := plus h (plus h U.data U.records) (number h 2)
  have T := WordAlgorithmMul.times h (number h 66) (U.src_cost h)
  exact CircuitGates.size_polynomial
    (C := fun x => circuit (A x) (66 * cost (A x))) h Q T

abbrev Queries (s : X → ℕ) := Σ x, Bits (s x)

def Observer (r : X → ℕ) (u : X → Word) (out : ∀ x, Bits (s x) → Word) : Prop :=
  Computes (fun i : Queries s => r i.1) (fun i => u i.1 ++ List.ofFn i.2)
    (fun i => out i.1 i.2)

private theorem strip (h : Fits r u) :
    Computes r (fun x => u x ++ [false,false]) u := by
  have F : Fits r (fun x => u x ++ [false,false]) := by
    apply (Poly.add h (const r 2)).mono
    intro x
    simp
  have n := WordAlgorithmSub.minus F (WordAlgorithmLength.length F) (number F 2)
  apply (WordAlgorithmSlice.take F (identity _ _) n).output
  intro x
  simp

theorem Uniform.reader (U : Uniform r u A) (h : Fits r u) (D : Observer r u out) :
    ∃ O : Machine, ∀ x, ∀ b : Bits (s x),
      Outputs O (r x) (u x ++ List.ofFn b ++ [false,false]) (out x b) := by
  have F : Fits (fun i : Queries s => r i.1) (fun i => u i.1 ++ List.ofFn i.2) := by
    apply ((Poly.add h (size h U.records)).restrict (fun i : Queries s => i.1)).mono
    intro i
    simp
  obtain ⟨O,writes⟩ := WordAlgorithmRelease.machine ((strip F).seq D) (fits_of_computes D F)
  exact ⟨O,fun x b => writes ⟨x,b⟩⟩

structure Implements (r : X → ℕ) (u : X → Word) (A : ∀ x, Program (q x) (s x))
    (out : ∀ x, Bits (s x) → Word) (I : Interface) : Prop where
  load : ∀ x, I.load (r x) (2^q x) (u x) = some (port (A x))
  read : ∀ x, ∀ b : Bits (s x), I.read (r x) (u x ++ List.ofFn b ++ [false,false]) = out x b

theorem installed (P : Hardware)
    (writes : ∀ x, Outputs P.gates (r x) (u x) (encode (packet (A x))))
    (reads : ∀ x, ∀ b : Bits (s x),
      Outputs P.observer (r x) (u x ++ List.ofFn b ++ [false,false]) (out x b)) :
    Implements r u A out (machine P) := by
  constructor
  · intro x
    obtain ⟨a,ran,ans⟩ := writes x
    have eq : CircuitModel.emitted P (r x) (u x) = some (encode (packet (A x))) := by
      rw [CircuitModel.emitted,ran,Option.map_some,ans]
    let Q := (encode (packet (A x))).length
    have bound : ∀ v, CircuitModel.emitted P (r x) (u x) = some v → v.length ≤ Q := by
      intro v e
      rw [eq] at e
      cases e
      exact le_rfl
    rw [← CircuitModel.call_machine P _ _ _ Q bound,eq]
    exact call_packet _ _ (decode_size (decode_encode _))
  · intro x b
    obtain ⟨a,ran,ans⟩ := reads x b
    have enough : P.observer.fuel (r x) ≤ (guarded P.observer).fuel (r x) - 1 := by
      simp only [guarded,Machine.fuel,Nat.add_mul,one_mul]
      have pos : 0 < (r x + 1)^P.observer.degree := by positivity
      omega
    have more := P.observer.program.run_more_fuel ran enough
    rw [CircuitModel.machine_read,more,Option.map_some,Option.getD_some,ans]

/-- The original generator and reader are ordinary polynomial-time
finite programs. The same calls and reads are also available from
public-size NAND circuits and a fixed quantum array. -/
theorem Uniform.implement (U : Uniform r u A) (h : Fits r u) (D : Observer r u out) :
    ∃ P : Hardware,
      (∀ x, Outputs P.gates (r x) (u x) (encode (packet (A x)))) ∧
      Implements r u A out (machine P) ∧
      Implements r u A out (Network.ofHardware P).denote := by
  obtain ⟨M,writes⟩ := WordAlgorithmRelease.machine (U.bytes h) (fits_of_computes (U.bytes h) h)
  obtain ⟨O,reads⟩ := U.reader h D
  let P : Hardware := ⟨M,O⟩
  have good : Implements r u A out (machine P) := installed P writes reads
  exact ⟨P,writes,good,by rw [Network.hardware_eq]; exact good⟩

end OwfCommit.CircuitDefer
