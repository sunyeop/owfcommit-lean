import OwfCommit.Circuits.Printing.Origin

/-!
# The joint experiment of a native statement source

Use the native matrix rows as the actual Kraus operators. The output
bound is a consequence of the observer's finite time bound. A single
measurement gives both the statement and the retained quantum memory.
-/
namespace OwfCommit.PrintedCircuit.Static.Origin

open ArgumentReduction RelationExecution ClassicalInteraction Matrix
open CircuitFreshSource (Source)
open CircuitAdaptiveSource (request)
open FreshAncilla (Simple results)
open FiniteGateSet (basis)
open SharedOpening (blankState)
open NPGenerator (Output Generator)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 340000
set_option maxRecDepth 2800

variable (A : Origin) (n : ℕ)

abbrev Path := Fin (2^A.width n * 2^0)

def row (i : A.Path n) : Operator (2^A.data n) :=
  A.circuit.K (request n).get (A.fitsData n) (results (A.width n) 0 i).1

def label (i : A.Path n) : Bits (A.width n) :=
  (basis _).symm (results (A.width n) 0 i).1

theorem row_eq (i : A.Path n) (a : Fin 1) :
    A.row n i = (A.install.measure n).instrument.kraus i a := by
  obtain ⟨b,rfl⟩ := (A.index n).surjective i
  change A.circuit.K (request n).get (A.fitsData n) ((A.index n).symm (A.index n b)) =
    (A.call n).run.instrument.kraus ((A.call n).outcome b) a
  rw [Equiv.symm_apply_apply,Simple.kraus]
  exact (A.prepare.choose_spec.2 n b).symm

theorem label_eq (i : A.Path n) : A.label n i = A.install.readout n i := by
  funext j
  exact (Fin.append_left _ _ j).symm

def encode (b : Bits (A.width n)) : Output (A.install.width n) :=
  ⟨⟨(A.out n b).length,Nat.lt_succ_of_le (A.install.out_le n b)⟩,(A.out n b).get⟩

def sample : HeavyParentInstrument.Program (Output (A.install.width n)) (2^A.data n) where
  Path := A.Path n
  pathFintype := inferInstance
  instrument := {
    rank := fun _ => 1
    kraus := fun i _ => A.row n i
    complete := by
      refine (Finset.sum_congr rfl ?_).trans (A.install.measure n).instrument.complete
      intro i _
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [A.row_eq n i j] }
  report := fun i => A.encode n (A.label n i)

theorem sample_eq : A.sample n = A.install.sourceMeasure n := by
  have f : (fun (i : A.Path n) (_ : Fin 1) => A.row n i) =
      (A.install.measure n).instrument.kraus := funext fun i => funext (A.row_eq n i)
  simp only [sample,f,label_eq]
  rfl

variable {R : Relation} (h : A.FalseOnly R)

def generate : Generator R where
  width := A.install.width n
  memory := 2^A.data n
  initial := blankState 0
  program := A.sample n
  falseOnSupport := by
    rw [A.sample_eq n]
    exact (A.install.generate ((A.false_iff R).mp h) n).falseOnSupport

theorem generate_eq : A.generate n h = A.install.generate ((A.false_iff R).mp h) n := by
  simp only [generate,sample_eq]
  rfl

theorem joint :
    ((A.generate n h).law.map fun s => (s.statement,s.prover)) = A.install.joint n := by
  rw [generate_eq,Source.generate_joint]

end
end OwfCommit.PrintedCircuit.Static.Origin
