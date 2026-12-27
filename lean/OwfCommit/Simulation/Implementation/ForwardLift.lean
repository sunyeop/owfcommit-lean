import OwfCommit.Simulation.Implementation.PhaseBackend
import OwfCommit.Extraction.CHV.QueryExecution
import OwfCommit.Simulation.Implementation.ForwardCost

/-! Coherent direct-sum extensions of dimension-indexed simulator words.
The extended alphabet names one direct-sum instruction for each source
instruction and embedding. Its instruction count is at this alphabet's level. -/
namespace OwfCommit.SZKForwardLift

open ClassicalInteraction GuessCircuitCost Matrix RewindCircuit SimulatorCost
open scoped Classical
noncomputable section

open private OwfCommit.CHVQueryExecution.includeBasis
  OwfCommit.CHVQueryExecution.include_isometry
  OwfCommit.CHVQueryExecution.extendGate
  OwfCommit.CHVQueryExecution.extendGate_apply
  OwfCommit.CHVQueryExecution.extendGate_star
  OwfCommit.CHVQueryExecution.extendGate_unitary from OwfCommit.Extraction.CHV.QueryExecution

/-- The coherent basis injection associated with a finite coordinate embedding. -/
def injection {a b : ℕ} (e : Fin a ↪ Fin b) : Rect a b :=
  OwfCommit.CHVQueryExecution.includeBasis e

theorem injection_gram {a b : ℕ} (e : Fin a ↪ Fin b) :
    (injection e)ᴴ * injection e = 1 := OwfCommit.CHVQueryExecution.include_isometry e

/-- Apply the old operator on the image of the injection and the identity on its
orthogonal complement. This construction does not measure the sector. -/
def extend {a b : ℕ} (e : Fin a ↪ Fin b) (U : Operator a) : Operator b :=
  OwfCommit.CHVQueryExecution.extendGate e U

theorem extend_eq {a b : ℕ} (e : Fin a ↪ Fin b) (U : Operator a) :
    extend e U = injection e * U * (injection e)ᴴ + (1 - injection e * (injection e)ᴴ) := rfl

theorem extend_injection {a b : ℕ} (e : Fin a ↪ Fin b) (U : Operator a) :
    extend e U * injection e = injection e * U := OwfCommit.CHVQueryExecution.extendGate_apply e U

theorem extend_complement {a b : ℕ} (e : Fin a ↪ Fin b) (U : Operator a) :
    extend e U * (1 - injection e * (injection e)ᴴ) = 1 - injection e * (injection e)ᴴ := by
  rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, extend_injection, extend_eq]
  abel

theorem extend_adjoint {a b : ℕ} (e : Fin a ↪ Fin b) (U : Operator a) :
    (extend e U)ᴴ = extend e Uᴴ := OwfCommit.CHVQueryExecution.extendGate_star e U

@[simp] theorem extend_one {a b : ℕ} (e : Fin a ↪ Fin b) : extend e 1 = 1 := by
  rw [extend_eq, Matrix.mul_one]
  abel

theorem extend_mul {a b : ℕ} (e : Fin a ↪ Fin b) (U V : Operator a) :
    extend e U * extend e V = extend e (U * V) := by
  conv_lhs => arg 2; rw [extend_eq]
  rw [Matrix.mul_add, ← Matrix.mul_assoc (extend e U), ← Matrix.mul_assoc (extend e U),
    extend_injection, extend_complement, Matrix.mul_assoc (injection e) U V, ← extend_eq]

structure Instruction (G : GateSet) (w : ℕ) where
  source : ℕ
  place : Fin source ↪ Fin w
  opcode : G.Instruction source

/-- This alphabet adds coherent direct-sum versions of the source instructions.
A hardware realization must implement these new instructions in its own alphabet. -/
def gateSet (G : GateSet) : GateSet where
  Instruction := Instruction G
  gate i := ⟨extend i.place (G.gate i.opcode).val,
    Matrix.mem_unitaryGroup_iff'.mpr (OwfCommit.CHVQueryExecution.extendGate_unitary _ _
      (Unitary.coe_star_mul_self (G.gate i.opcode)))⟩

def liftStep {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (s : Step G a) : Step (gateSet G) b :=
  (⟨a, e, s.1⟩, s.2)

def liftWord {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (code : List (Step G a)) :
    List (Step (gateSet G) b) := code.map (liftStep e)

@[simp] theorem liftWord_length {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (code : List (Step G a)) :
    (liftWord e code).length = code.length := List.length_map _

theorem step_liftStep {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (s : Step G a) :
    step (liftStep e s) = extend e (step s) := by
  obtain ⟨g,rev⟩ := s
  cases rev
  · rfl
  · exact extend_adjoint e (G.gate g).val

theorem run_liftWord {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (code : List (Step G a)) :
    run (liftWord e code) = extend e (run code) := by
  induction code with
  | nil => exact (extend_one e).symm
  | cons s code ih =>
    change run (liftWord e code) * step (liftStep e s) = extend e (run code * step s)
    rw [ih, step_liftStep, extend_mul]

theorem run_liftWord_injection {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (code : List (Step G a)) :
    run (liftWord e code) * injection e = injection e * run code := by
  rw [run_liftWord, extend_injection]

theorem run_liftWord_withReference {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b)
    (code : List (Step G a)) (r : ℕ) :
    RewindCircuit.extend r (run (liftWord e code)) * RewindCircuit.extend r (injection e) =
      RewindCircuit.extend r (injection e) * RewindCircuit.extend r (run code) := by
  rw [← RewindCircuit.extend_mul, run_liftWord_injection, RewindCircuit.extend_mul]

theorem interpret_liftWord {G : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) {O : Type}
    (code : O → List (Step G a)) (l : List O) :
    interpret (fun o => run (liftWord e (code o))) l = extend e (interpret (run ∘ code) l) := by
  induction l with
  | nil => exact (extend_one e).symm
  | cons o l ih =>
    rw [interpret, interpret, ih, run_liftWord, extend_mul]
    rfl

/-- If a physical alphabet supplies exact words for the new instructions,
the unfolded word implements the same direct-sum action at the stated per-op cost. -/
theorem physical_liftWord {G H : GateSet} {a b : ℕ} (e : Fin a ↪ Fin b) (code : List (Step G a))
    (D : SZKForwardCost.Substitution (gateSet G) H b) (q : ℕ)
    (each : ∀ op, (D.word op).length ≤ q) :
    run (D.decode (liftWord e code)) = extend e (run code) ∧
      (D.decode (liftWord e code)).length ≤ q * code.length := by
  refine ⟨(D.run_decode _).trans (run_liftWord e code), ?_⟩
  simpa only [liftWord_length] using D.length_decode_le (liftWord e code) q each

end
end OwfCommit.SZKForwardLift
