import OwfCommit.Circuits.Control.DeferUniform
import OwfCommit.Circuits.Inverters.InverterForward

/-!
# Public-size adaptive circuits for the one-wayness experiment

The classical input is the image followed by fresh fair bits. Generated
NAND circuits specify each source instruction by its two tag bits,
three physical addresses and uncontrolled data word. The publicly
bounded list may depend on the input. Measurement outcomes within the
call enter only through the explicit record and NAND operations.
-/
namespace OwfCommit.CircuitAdaptiveInverter

open CircuitDefer
open CircuitInverter (Input query extent Sized size_computed)
open CircuitBoolean (Direct)
open WordAlgorithmCalc (Computes Fits)
open WordAlgorithmGrowth (Poly self)
open WordAlgorithmJoin (digits)
open GateArithmeticTable (room source extended)
open WordAlgorithmSequence (serial)
open GateStream (encodeStep)
open UniformInverter (Readout)

set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

section Fields
variable {X : Type} {u v : X → Message} {r : X → ℕ}

/-- The NAND netlist is generated from its input length alone. -/
def Field (u v : X → Message) : Prop :=
  ∃ f, Direct f ∧ ∀ x, f (u x) = v x

theorem Field.computes (F : Field u v) (h : Fits r u) : Computes r u v := by
  obtain ⟨f,D,e⟩ := F
  exact ((D.uniform.computes.restrict u).raise h).output e

theorem Field.of_computes (F : Computes r u v) (h : Poly (fun x => (u x).length) r) :
    Field u v := by
  obtain ⟨f,D,e⟩ := CircuitSimulatorMask.extension (u := u) (F.raise h)
  exact ⟨f,D.direct,e⟩

end Fields

variable {q s : ℕ → ℕ}

abbrev Family (q s : ℕ → ℕ) := ∀ x : Input, Program (q x.1) (s x.1)

abbrev Slot (A : Family q s) := WordAlgorithmLoop.Range (counts A)

abbrev address (A : Family q s) := extended (counts A) query

def instruction (A : Family q s) (i : Slot A) := describe ((A i.1).get i.2)

/-- Uniform source fields. In particular the code field contains the
ungated source word, with no target gates or target addresses supplied. -/
structure Generated (A : Family q s) : Prop where
  count : Field query (digits (counts A))
  quantum : Field (address A) (fun i => [(instruction A i).quantum])
  extra : Field (address A) (fun i => [(instruction A i).extra])
  j : Field (address A) (digits fun i => (instruction A i).j)
  a : Field (address A) (digits fun i => (instruction A i).a)
  b : Field (address A) (digits fun i => (instruction A i).b)
  code : Field (address A) (fun i => serial encodeStep (instruction A i).code)

theorem Generated.uniform {A : Family q s} (F : Generated A) (Q : Sized q) (S : Sized s) :
    Uniform extent query A := by
  have h : Fits extent query := self extent
  have N := F.count.computes h
  have E := room h N
  exact ⟨Q.invoke h size_computed,S.invoke h size_computed,N,
    F.quantum.computes E,F.extra.computes E,F.j.computes E,F.a.computes E,
    F.b.computes E,F.code.computes E⟩

theorem Generated.of_uniform {A : Family q s} (U : Uniform extent query A) : Generated A := by
  have h : Poly (fun i : Slot A => (address A i).length) (source (counts A) extent) := by
    apply (self _).mono
    intro i
    simp only [address,extended,source,extent,WordAlgorithmPair.pack_len]
    omega
  exact ⟨Field.of_computes U.count (self _),Field.of_computes U.slot.quantum h,
    Field.of_computes U.slot.extra h,Field.of_computes U.slot.j h,
    Field.of_computes U.slot.a h,Field.of_computes U.slot.b h,
    Field.of_computes U.slot.code h⟩

/-- The worst-case clock includes the full physical source words, even
when disabled, plus one step per slot including empty words. -/
def charge (A : Family q s) (x : Input) := (A x).length + cost (A x)

structure Inverter where
  coins : ℕ → ℕ
  data : ℕ → ℕ
  records : ℕ → ℕ
  layout : Readout
  program : Family data records
  valid : ∀ x, Valid (program x)
  coins_uniform : Sized coins
  data_uniform : Sized data
  records_uniform : Sized records
  generated : Generated program
  worst_case : Poly Prod.fst (charge program)

namespace Inverter
variable (A : Inverter)

theorem uniform : Uniform extent query A.program :=
  A.generated.uniform A.data_uniform A.records_uniform

/-- The number of sweeps is independent of the query and its coins.
Any fixed witness for the polynomial bound can be used. -/
noncomputable def sweeps (n : ℕ) :=
  (66 * A.worst_case.choose) * (n+1)^A.worst_case.choose_spec.choose

theorem time (x : Input) : 66 * cost (A.program x) ≤ A.sweeps x.1 := by
  have le : cost (A.program x) ≤ charge A.program x := Nat.le_add_left _ _
  rw [sweeps,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (le.trans (A.worst_case.choose_spec.choose_spec x))

theorem sweeps_uniform : Sized A.sweeps :=
  (CircuitInverter.sized_iff _).mpr (WordAlgorithmMul.fuel
    (WordAlgorithmJoin.fit.mpr (self id)) (WordAlgorithmCalc.identity id (digits id))
    (66 * A.worst_case.choose) A.worst_case.choose_spec.choose)

theorem width_uniform : Sized (fun n => A.data n + A.records n + 2) :=
  (A.data_uniform.add A.records_uniform).add
    ((CircuitInverter.sized_iff _).mpr
      (WordAlgorithmJoin.number (WordAlgorithmJoin.fit.mpr (self id)) 2))

end Inverter
end OwfCommit.CircuitAdaptiveInverter
