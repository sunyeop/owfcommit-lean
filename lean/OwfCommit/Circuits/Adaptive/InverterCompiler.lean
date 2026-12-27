import OwfCommit.Circuits.Adaptive.InverterBorn
import OwfCommit.Circuits.Adaptive.InverterSource
import OwfCommit.Circuits.GateLists.GatesUniform

/-!
# Exact per-input translations in both directions

The fixed target circuit uses a public polynomial sweep bound, measured
records and two clean work wires. If the original readout is malformed,
the entire target array is disabled so that extra wires cannot turn an
invalid output into a successful one. The converse has no measurements
before readout and no record wires.
-/
namespace OwfCommit.CircuitAdaptiveInverter

open CircuitDefer
open CircuitInverter (Input query extent size_computed size_zero)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmGrowth (Poly self const)
open WordAlgorithmJoin (digits number)
open WordAlgorithmRelease (literal)
open GateArithmeticTable (room source extended)
open VerifierInputList (Commands)
open GateStream (rawStep encodeStep)
open UniformInverter (PhysicalStep)
open CircuitGates (place)
open scoped Classical

noncomputable section
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Inverter
variable (A : Inverter)

/-- Before averaging over the public fair tape, on every payload. -/
def execute (x : Input) : PMF (Option (Bits x.1)) :=
  observe (A.program x) (A.valid x) A.layout x.1

def run (d : ℕ → ℕ) : InverterLaw d := fun n y =>
  (PMF.uniformOfFintype (Bits (A.coins n))).bind fun z =>
    A.execute (n,List.ofFn y ++ List.ofFn z)

def word (x : Input) : List (PhysicalStep (A.data x.1 + A.records x.1 + 2)) :=
  if A.layout.Fits x.1 (A.data x.1) then compile (A.program x) else []

theorem word_length (x : Input) : (A.word x).length ≤ A.sweeps x.1 := by
  unfold word
  split
  · exact (compile_length _).trans (A.time x)
  · exact Nat.zero_le _

theorem commands : Commands extent query (fun x => (A.word x).map rawStep) := by
  have h : Fits extent query := self extent
  have valid := CircuitInverter.fits_computed A.layout h size_computed A.uniform.data
  have yes := A.uniform.forward h
  have no := literal h (WordAlgorithmSequence.serial encodeStep [])
  apply (WordAlgorithmPredicate.iteWord h valid yes no).output
  intro x
  change _ = WordAlgorithmSequence.serial encodeStep ((A.word x).map rawStep)
  by_cases fit : A.layout.Fits x.1 (A.data x.1) <;> simp only [word,fit,ite_true,ite_false,List.map_nil]

def fixed : CircuitInverter.Inverter where
  coins := A.coins
  qubits n := A.data n + A.records n + 2
  sweeps := A.sweeps
  layout := A.layout
  circuit x := place (A.sweeps x.1) (A.word x)
  fixed _ := rfl
  coins_uniform := A.coins_uniform
  qubits_uniform := A.width_uniform
  sweeps_uniform := A.sweeps_uniform
  controller := by
    obtain ⟨f,h,E⟩ := CircuitSimulatorMask.access (u := query)
      (w := A.word) (t := fun x => A.sweeps x.1) A.commands
    exact ⟨f,h.direct,E⟩

theorem fixed_execute (x : Input) : A.fixed.execute x = A.execute x := by
  change (CircuitBorn.born (place (A.sweeps x.1) (A.word x))).map
    (A.layout.read x.1 (A.data x.1 + A.records x.1 + 2)) = _
  by_cases fit : A.layout.Fits x.1 (A.data x.1)
  · rw [word,ite_eq_left fit]
    exact observe_deferred (A.program x) (A.valid x) _ (A.time x) A.layout x.1 fit
  · rw [word,ite_eq_right fit,CircuitBorn.read_empty]
    exact (reject (A.program x) (A.valid x) _ _ fit).symm

theorem fixed_run (d : ℕ → ℕ) : A.fixed.run d = A.run d := by
  funext n y
  simp only [CircuitInverter.Inverter.run,run,fixed_execute]
  rfl

theorem site_bound (x : Input) : (A.fixed.circuit x).size ≤
    A.sweeps x.1 * (10 * (A.data x.1 + A.records x.1 + 2 + 1)^3) :=
  A.fixed.site_bound x

theorem polynomial : Poly id (fun n =>
    A.coins n + (A.data n + A.records n + 2) +
      A.sweeps n * (10 * (A.data n + A.records n + 2 + 1)^3)) :=
  A.fixed.polynomial

end Inverter

section Inclusion
variable (B : CircuitInverter.Inverter)

/-- No write or read of a record is necessary for a fixed circuit. -/
def unmeasured : Family B.qubits (fun _ => 0) := fun x => bare (B.circuit x)

theorem unmeasured_uniform : Uniform extent query (unmeasured B) := by
  have h : Fits extent query := self extent
  have Q := B.qubits_uniform.invoke h size_computed
  have D : Computes extent query (digits fun x => (B.circuit x).depth) :=
    (B.sweeps_uniform.invoke h size_computed).output
      fun x => congrArg StackProgramUnary.ones (B.fixed x).symm
  have gates := CircuitGates.commands_of_access (C := B.circuit) h Q D B.access.access
  have N : Computes extent query (digits (counts (unmeasured B))) := number h 1
  refine ⟨Q,number h 0,N,?_⟩
  have E := room h N
  have key := WordAlgorithmPair.tail E
  have W := key.seq (gates.restrict (fun i : Slot (unmeasured B) => i.1))
  have e : (fun i : Slot (unmeasured B) =>
      describe ((unmeasured B i.1).get i.2)) =
      fun i => (⟨true,false,0,0,0,(B.circuit i.1).word.map rawStep⟩ : Descriptor) := by
    funext i
    have only : (unmeasured B i.1).get i.2 = .gates none (B.circuit i.1).word := by
      simp [unmeasured,bare]
    rw [only]
    rfl
  rw [e]
  exact ⟨literal E [true],literal E [false],number E 0,number E 0,number E 0,W⟩

theorem unmeasured_bound : Poly Prod.fst (charge (unmeasured B)) := by
  have P : Poly id B.sites := B.sweeps_uniform.poly.mul
    ((const id 10).mul ((B.qubits_uniform.poly.add (const id 1)).pow 3))
  apply (((const id 1).add P).restrict (Prod.fst : Input → ℕ)).mono
  intro x
  change 1 + ((B.circuit x).word.length + 0) ≤ 1 + B.sites x.1
  rw [Nat.add_zero]
  exact Nat.add_le_add_left ((B.circuit x).word_length_le.trans (B.site_bound x)) _

def ofFixed : Inverter where
  coins := B.coins
  data := B.qubits
  records _ := 0
  layout := B.layout
  program := unmeasured B
  valid x := bare_valid (B.circuit x)
  coins_uniform := B.coins_uniform
  data_uniform := B.qubits_uniform
  records_uniform := size_zero
  generated := Generated.of_uniform (unmeasured_uniform B)
  worst_case := unmeasured_bound B

theorem ofFixed_execute (x : Input) : (ofFixed B).execute x = B.execute x :=
  observe_bare (B.circuit x) B.layout x.1

theorem ofFixed_run (d : ℕ → ℕ) : (ofFixed B).run d = B.run d := by
  funext n y
  simp only [CircuitInverter.Inverter.run,Inverter.run,ofFixed_execute]
  rfl

end Inclusion
end
end OwfCommit.CircuitAdaptiveInverter
