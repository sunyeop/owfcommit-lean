import OwfCommit.Circuits.Adaptive.Source

/-!
# Sampling directly from an adaptive statement source

The interface's cap is irrelevant to this generator. Its output width is
bounded on *every* history by the observer's uniform running time. The
initial measurement and the state conditioned on a history are those
of the original adaptive circuit.
-/
namespace OwfCommit.CircuitAdaptiveSource.Source

open ArgumentReduction RelationExecution ProverInstruments SourceStopExecution
open NPGenerator (Generator Output)
open SharedOpening (blankState)
open WordAlgorithmGrowth (Poly)
open scoped Classical

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable (A : Source) {R : Relation}

theorem out_bound :
    ∃ c k : ℕ, ∀ n h, (A.out n h).length ≤ c * (n+1)^k := by
  obtain ⟨c,k,H⟩ := A.generated.bound fits
  exact ⟨c,k,fun n h => H ⟨n,h⟩⟩

def width (n : ℕ) : ℕ :=
  A.out_bound.choose * (n+1)^A.out_bound.choose_spec.choose

theorem width_poly : Poly id A.width :=
  ⟨A.out_bound.choose,A.out_bound.choose_spec.choose,fun _ => le_rfl⟩

theorem out_le (n : ℕ) (h : Bits (A.records n)) :
    (A.out n h).length ≤ A.width n :=
  A.out_bound.choose_spec.choose_spec n h

def sourceMeasure (n : ℕ) :
    HeavyParentInstrument.Program (Output (A.width n)) (2^A.data n) where
  Path := Fin (2^A.records n)
  pathFintype := inferInstance
  instrument := (A.measure n).instrument
  report i :=
    let s := A.statement n i
    ⟨⟨s.length,Nat.lt_succ_of_le (A.out_le n _)⟩,s.get⟩

theorem report_eq (n : ℕ) (i : Fin (2^A.records n)) :
    NPGenerator.statement ((A.sourceMeasure n).report i) = A.statement n i :=
  List.ofFn_get _

def generate (h : A.FalseOnly R) (n : ℕ) : Generator R where
  width := A.width n
  memory := 2^A.data n
  initial := blankState 0
  program := A.sourceMeasure n
  falseOnSupport i hi := by rw [A.report_eq]; exact h n i hi

def law (n : ℕ) : PMF (Fin (2^A.records n)) :=
  Quantum.law (A.measure n).instrument (blankState 0)

def posterior (n : ℕ) (i : Fin (2^A.records n)) : State (2^A.data n) :=
  Quantum.posterior (A.measure n).instrument (blankState 0) i

def workspace {d : ℕ} (ρ : State d) : Workspace :=
  ⟨d,ρ.density,ρ.positive,ρ.normalized⟩

/-- A single sampled history determines both the output word and memory.
Different histories reporting the same word may retain different states. -/
def joint (n : ℕ) : PMF (Message × Workspace) :=
  (A.law n).map fun i => (A.statement n i,workspace (A.posterior n i))

theorem joint_law (G : Generator R) :
    (G.law.map fun x => (x.statement,x.prover)) =
      (Quantum.law G.program.instrument G.initial).map (fun i =>
        (NPGenerator.statement (G.program.report i),
          workspace (Quantum.posterior G.program.instrument G.initial i))) := by
  rw [G.joint_law,HeavyParentInstrument.Program.run,PreKeyInstrument.measured,
    PMF.map_comp,PMF.map_comp]
  rfl

theorem generate_joint (h : A.FalseOnly R) (n : ℕ) :
    ((A.generate h n).law.map fun x => (x.statement,x.prover)) = A.joint n := by
  rw [joint_law]
  apply congrArg (fun f => (A.law n).map f)
  funext i
  exact Prod.ext (A.report_eq n i) rfl

/-- An output occurs exactly when a positive Born branch reports it
and has its prescribed conditional memory. -/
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
end OwfCommit.CircuitAdaptiveSource.Source
