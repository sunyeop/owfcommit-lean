import OwfCommit.Circuits.Ancillas.Source
import OwfCommit.Circuits.Adaptive.SourceLawNative

/-!
# Original joint law of the statement and the retained private state

A path is a terminal work outcome together with a classical history.
Only the retained prefix of the state belongs to the prover after the
measurement. The output bound comes from the original observer.
-/
namespace OwfCommit.CircuitFreshSource.Source

open ArgumentReduction RelationExecution ProverInstruments SourceStopExecution
open NPGenerator (Generator Output)
open SharedOpening (blankState)
open CircuitAdaptiveSource (fits)
open CircuitAdaptiveSource.Source (workspace joint_law)
open AdaptiveVerifier (ceiling dominates ceiling_poly)
open WordAlgorithmGrowth (Poly)

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000

variable (A : Source) {R : Relation}

def width := ceiling (A.generated.bound fits)

theorem width_poly : Poly id A.width := ceiling_poly _

theorem out_le (n : ℕ) (h : Bits (A.work n + A.records n)) :
    (A.out n h).length ≤ A.width n :=
  dominates (A.generated.bound fits) ⟨n,h⟩

def sourceMeasure (n : ℕ) :
    HeavyParentInstrument.Program (Output (A.width n)) (2^A.data n) where
  Path := A.Outcome n
  pathFintype := inferInstance
  instrument := (A.measure n).instrument
  report i :=
    let s := A.statement n i
    ⟨⟨s.length,Nat.lt_succ_of_le (A.out_le n (A.readout n i))⟩,s.get⟩

theorem report_eq (n : ℕ) (i : A.Outcome n) :
    NPGenerator.statement ((A.sourceMeasure n).report i) = A.statement n i :=
  List.ofFn_get _

def generate (h : A.FalseOnly R) (n : ℕ) : Generator R where
  width := A.width n
  memory := 2^A.data n
  initial := blankState 0
  program := A.sourceMeasure n
  falseOnSupport i hi := by rw [A.report_eq]; exact h n i hi

def posterior (n : ℕ) (i : A.Outcome n) : State (2^A.data n) :=
  Quantum.posterior (A.measure n).instrument (blankState 0) i

def joint (n : ℕ) : PMF (Message × Workspace) :=
  (A.law n).map fun i => (A.statement n i,workspace (A.posterior n i))

theorem generate_joint (h : A.FalseOnly R) (n : ℕ) :
    ((A.generate h n).law.map fun x => (x.statement,x.prover)) = A.joint n := by
  rw [joint_law]
  apply congrArg (fun f => (A.law n).map f)
  funext i
  exact Prod.ext (A.report_eq n i) rfl

theorem joint_support (n : ℕ) (x : Message) (ρ : Workspace) :
    (x,ρ) ∈ (A.joint n).support ↔
      ∃ i ∈ (A.law n).support, A.statement n i = x ∧ workspace (A.posterior n i) = ρ := by
  simp only [joint,PMF.mem_support_map_iff,Prod.mk.injEq]

theorem false_iff_joint (R : Relation) :
    A.FalseOnly R ↔ ∀ n, ∀ z ∈ (A.joint n).support, ¬ HasWitness R z.1 := by
  constructor
  · rintro h n ⟨x,ρ⟩ hz
    obtain ⟨i,hi,rfl,_⟩ := (A.joint_support n x ρ).mp hz
    exact h n i hi
  · intro h n i hi
    exact h n (A.statement n i,workspace (A.posterior n i))
      ((A.joint_support n _ _).mpr ⟨i,hi,rfl,rfl⟩)

end
end OwfCommit.CircuitFreshSource.Source
