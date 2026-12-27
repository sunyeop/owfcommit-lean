import OwfCommit.Circuits.Honest.PublicLength
import OwfCommit.Circuits.Turing.MathlibTM
import OwfCommit.Circuits.Frontier.Simulation

/-!
# Mathlib TM0 control of sequential string commitments

An adversary may choose a variable number of measured wires after every
classical message. A finite machine computes each type of answer on its
serialized query, including the enable bit of any addressed location.
Width and cap use unary size alone. The supplied length is not advice to
any of these machines. It bounds the index of the requested coordinate.
-/
namespace OwfCommit.FrontierCircuit.Strings

open UniformTuringMachine (Polynomial)
open CircuitStringCommitment (Sender Query NandUniform NandGenerated Nand NandIndex
  activeCount observation privateWord coordinate reported opened)
open CircuitSimulatorMask (request)
open FiniteGateSet (Local)
open CircuitGates (Circuit)
open WordAlgorithmJoin (digits)
open StackProgramUnary (ones)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {m : ℕ → ℕ}

def Generated (m : ℕ → ℕ) := Polynomial id ones (fun n => ones (m n))

theorem generated_iff : Generated m ↔ StringCommitment.Generated m := by
  rw [Generated,LengthBridge.generated_iff_outputs]
  exact UniformTuringMachine.machine_iff (by
    simp only [ones,List.length_replicate]
    exact WordAlgorithmGrowth.self id)

theorem nand_generated_iff : Generated m ↔ NandGenerated m :=
  generated_iff.trans CircuitStringCommitment.nand_generated_iff.symm

variable {Y : Type} {q : Y → ℕ} (v w : Y → Message) (C : ∀ y, Circuit (q y))

def Computes : Prop :=
  ∃ f, Polynomial List.length id f ∧ ∀ y, f (v y) = w y

theorem ordinary_iff (f : Message → Message) :
    Polynomial List.length id f ↔ CircuitBoolean.Uniform f :=
  (UniformTuringMachine.computes_iff f).trans (CircuitBoolean.uniform_iff f).symm

theorem computes_iff : Computes v w ↔ Nand v w :=
  exists_congr fun f => and_congr (ordinary_iff f) Iff.rfl

structure Switches : Prop where
  depth : Computes v (digits fun y => (C y).depth)
  enable : ∃ f, Polynomial List.length id f ∧
    ∀ y (k : Fin (C y).depth) (g : Local (q y)) (b : Bool),
      f (request (v y) k.val g b) = [(C y).enabled k g b]

theorem switches_iff : Switches v C ↔ NandIndex v C := by
  constructor
  · rintro ⟨d,f,h,e⟩
    exact ⟨(computes_iff _ _).mp d,f,(ordinary_iff _).mp h,e⟩
  · rintro ⟨d,f,h,e⟩
    exact ⟨(computes_iff _ _).mpr d,f,(ordinary_iff _).mpr h,e⟩

variable (A : Sender m)

structure Uniform : Prop where
  width : Generated A.width
  cap : Generated A.cap
  env : ∀ n h c, A.env n h c ≤ A.cap n
  sweeps : ∀ n h c, (A.send n h c).depth ≤ A.cap n
  enabled : ∀ n h c, activeCount (A.send n h c) ≤ A.cap n
  length : ∀ n h c i, (A.report n h c i).1.length ≤ A.cap n ∧
    (A.report n h c i).2.length ≤ A.cap n
  ancillas : Computes Query.word (digits fun z => A.env z.n z.history z.control)
  send : Switches Query.word (fun z => A.send z.n z.history z.control)
  message : Computes (observation A) (fun z => (reported A z).1)
  next : Computes (observation A) (fun z => (reported A z).2)
  prepare : Switches Query.word (fun z => A.prepare z.n z.history z.control)
  read : Switches Query.word (fun z => A.read z.n z.history z.control)
  bit : Computes (coordinate A) (fun z => [(opened A z).1])
  witness : Computes (coordinate A) (fun z => (opened A z).2)
  accept : Computes (privateWord A) (fun z => [A.accept z.1.n z.1.history z.1.control z.2])

theorem uniform_iff : Uniform A ↔ NandUniform A := by
  constructor
  · intro a
    exact ⟨nand_generated_iff.mp a.width,nand_generated_iff.mp a.cap,
      a.env,a.sweeps,a.enabled,a.length,(computes_iff _ _).mp a.ancillas,
      (switches_iff _ _).mp a.send,(computes_iff _ _).mp a.message,
      (computes_iff _ _).mp a.next,(switches_iff _ _).mp a.prepare,
      (switches_iff _ _).mp a.read,(computes_iff _ _).mp a.bit,
      (computes_iff _ _).mp a.witness,(computes_iff _ _).mp a.accept⟩
  · intro a
    exact ⟨nand_generated_iff.mpr a.width,nand_generated_iff.mpr a.cap,
      a.env,a.sweeps,a.enabled,a.length,(computes_iff _ _).mpr a.ancillas,
      (switches_iff _ _).mpr a.send,(computes_iff _ _).mpr a.message,
      (computes_iff _ _).mpr a.next,(switches_iff _ _).mpr a.prepare,
      (switches_iff _ _).mpr a.read,(computes_iff _ _).mpr a.bit,
      (computes_iff _ _).mpr a.witness,(computes_iff _ _).mpr a.accept⟩

end OwfCommit.FrontierCircuit.Strings
