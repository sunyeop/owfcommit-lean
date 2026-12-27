import OwfCommit.Arguments.Graph.DirectedHamiltonian
import OwfCommit.Machines.UniformWordMachine

/-!
# Uniform programs for the directed graph reduction

The statement machine writes a graph. The witness machine writes a cyclic ordering.
Their step counts and output lengths come from the same runs.
-/
namespace OwfCommit.UniformDirectedCompiler

open ArgumentReduction DirectedHamiltonian UniformWordMachine

/-- A zero-terminated stream of tagged bits. Its suffix can carry other inputs. -/
def field : Message → Message
  | [] => [false]
  | b::xs => true::b::field xs

/-- The statement in a self-delimiting field followed by the unary security parameter. -/
def statementInput (n : ℕ) (x : Message) := field x ++ List.replicate n true
/-- Prefix the public input with a self-delimiting witness field. -/
def witnessInput (n : ℕ) (x w : Message) := field w ++ statementInput n x

def result (M : Machine) (size : ℕ) (input : Message) : Result :=
  (M.run size input).getD ⟨[],0⟩

private theorem result_bounds (M : Machine) (size : ℕ) (input : Message) :
    (result M size input).output.length ≤ (result M size input).steps ∧
    (result M size input).steps ≤ M.fuel size := by
  unfold result
  cases h : M.run size input with
  | none => simp
  | some out => exact M.run_bounds h

/-- Both machines halt at every security parameter and on every input. A target witness
implies the existence of a source witness, and the witness machine maps every valid
source pair to a valid target pair. -/
structure Compiler (R : Relation) where
  statements : Machine
  witnesses : Machine
  statementsHalt : ∀ n x, (statements.run (n+x.length) (statementInput n x)).isSome
  witnessesHalt : ∀ n x w, (witnesses.run (n+x.length+w.length) (witnessInput n x w)).isSome
  reflect : ∀ n x, HasWitness relation (result statements (n+x.length) (statementInput n x)).output → HasWitness R x
  preserve : ∀ n x w, R x w → relation (result statements (n+x.length) (statementInput n x)).output
    (result witnesses (n+x.length+w.length) (witnessInput n x w)).output

private theorem dominates (a b c e : ℕ) (size : ℕ) :
    size+1 + a*(size+1)^b + c*(size+1)^e ≤ (1+a+c)*(size+1)^(max 1 (max b e)) := by
  let k := max 1 (max b e)
  have base : 1 ≤ size+1 := by omega
  have lin : size+1 ≤ (size+1)^k := by
    simpa using Nat.pow_le_pow_right base (le_max_left 1 (max b e))
  have left := Nat.mul_le_mul_left a (Nat.pow_le_pow_right base (show b ≤ k from
    (le_max_left b e).trans (le_max_right _ _)))
  have right := Nat.mul_le_mul_left c (Nat.pow_le_pow_right base (show e ≤ k from
    (le_max_right b e).trans (le_max_right _ _)))
  simpa only [k,Nat.add_mul,one_mul] using Nat.add_le_add (Nat.add_le_add lin left) right

/-- Use the actual machine outputs and step counts as the binary reduction and its running
times. -/
def Compiler.toBinary {R} (C : Compiler R) : BinaryCompiler R where
  statement n x := (result C.statements (n+x.length) (statementInput n x)).output
  witness n x w := (result C.witnesses (n+x.length+w.length) (witnessInput n x w)).output
  statementTime n x := (result C.statements (n+x.length) (statementInput n x)).steps
  witnessTime n x w := (result C.witnesses (n+x.length+w.length) (witnessInput n x w)).steps
  statementBound := by
    let M := C.statements
    refine ⟨1+M.coefficient+M.coefficient, max 1 (max M.degree M.degree),fun n x => ?_⟩
    have h := result_bounds M (n+x.length) (statementInput n x)
    have l := h.1.trans h.2
    exact (show _ ≤ (n+x.length+1)+M.fuel (n+x.length)+M.fuel (n+x.length) by dsimp only [M] at *; omega).trans
      (dominates _ _ _ _ _)
  witnessBound := by
    let M := C.statements
    let W := C.witnesses
    refine ⟨1+M.coefficient+(2*W.coefficient), max 1 (max M.degree W.degree),fun n x w => ?_⟩
    let s := n+x.length+w.length
    have h := result_bounds M (n+x.length) (statementInput n x)
    have hw := result_bounds W s (witnessInput n x w)
    have hs : M.fuel (n+x.length) ≤ M.fuel s :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp [s]; omega) _)
    have l := h.1.trans (h.2.trans hs)
    have l' := hw.1.trans hw.2
    have total := dominates M.coefficient M.degree (2*W.coefficient) W.degree s
    rw [Nat.mul_assoc] at total
    exact (show _ ≤ (s+1)+M.fuel s+2*W.fuel s by dsimp only [M,W,s] at *; omega).trans total
  reflect := C.reflect
  preserve := C.preserve

/-- The statement machine realizes both the specified graph encoding and the recorded
execution time. -/
theorem statement_run {R} (C : Compiler R) (n : ℕ) (x : Message) :
    C.statements.run (n+x.length) (statementInput n x) =
      some ⟨C.toBinary.statement n x,C.toBinary.statementTime n x⟩ := by
  have h := C.statementsHalt n x
  unfold Compiler.toBinary result
  cases hr : C.statements.run (n+x.length) (statementInput n x) <;> simp_all

/-- The witness machine realizes both the specified ordering and the recorded execution
time. -/
theorem witness_run {R} (C : Compiler R) (n : ℕ) (x w : Message) :
    C.witnesses.run (n+x.length+w.length) (witnessInput n x w) =
      some ⟨C.toBinary.witness n x w,C.toBinary.witnessTime n x w⟩ := by
  have h := C.witnessesHalt n x w
  unfold Compiler.toBinary result
  cases hr : C.witnesses.run (n+x.length+w.length) (witnessInput n x w) <;> simp_all

end OwfCommit.UniformDirectedCompiler
