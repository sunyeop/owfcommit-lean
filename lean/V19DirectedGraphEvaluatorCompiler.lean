import V19DirectedGraphEvaluatorWord
import V19UniformDirectedCompiler

/-! Use the completed finite statement machine's actual output as the
input of the addressed adjacency word. -/
namespace OwfCommit.V19DirectedGraphEvaluatorCompiler

open ArgumentReduction DirectedHamiltonian HamiltonianProtocol SimulatorCost V19FiniteGateSet
open V19UniformDirectedCompiler V19UniformWordMachine
open V19ReversibleTransducerLogic (Layout)

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

abbrev capacity {R : Relation} (C : Compiler R) (n : ℕ) (x : Message) : ℕ :=
  C.statements.fuel (n+x.length)+1

theorem statement_output_fits {R : Relation} (C : Compiler R) (n : ℕ) (x : Message) :
    (C.toBinary.statement n x).length < capacity C n x := by
  have bounds := C.statements.run_bounds (statement_run C n x)
  exact (bounds.1.trans bounds.2).trans_lt (Nat.lt_succ_self _)

noncomputable section

/-- After the actual statement call, the same finite gate evaluator
computes the adjacency value of the expanded target at the requested edge. -/
theorem statement_entry {R : Relation} (C : Compiler R) (n : ℕ) (x : Message) {q : ℕ}
    (L : Layout q (2*capacity C n x) 1)
    (e : Edge (C.toBinary.toReduction.target n x).vertices)
    (a b : Bits q)
    (loaded : V19ReversibleTransducerLogic.read L b =
      V19ReversibleTransducerIO.inputCode (capacity C n x) (C.toBinary.statement n x)) :
    run (V19DirectedGraphEvaluatorWord.word L e.val.1.val e.val.2.val) (basis q a) (basis q b) =
      if a = Function.update b (L.output 0)
        (xor (b (L.output 0)) ((C.toBinary.toReduction.target n x).graph e)) then 1 else 0 := by
  have target : V19DirectedGraphEvaluator.targetBit (C.toBinary.statement n x) e.val.1.val e.val.2.val =
      (C.toBinary.toReduction.target n x).graph e := by
    rw [← V19DirectedGraphEvaluator.answer_eq]
    exact V19DirectedGraphEvaluator.answer_target n (C.toBinary.statement n x) e
  rw [V19DirectedGraphEvaluatorWord.word_entry L _ _ _ (statement_output_fits C n x) b a loaded,target]

theorem run_then_edge {R : Relation} (C : Compiler R) (n : ℕ) (x : Message) {q : ℕ}
    (L : Layout q (2*capacity C n x) 1)
    (e : Edge (C.toBinary.toReduction.target n x).vertices)
    {out : Result} (complete : C.statements.run (n+x.length) (statementInput n x) = some out)
    (a b : Bits q)
    (loaded : V19ReversibleTransducerLogic.read L b =
      V19ReversibleTransducerIO.inputCode (capacity C n x) out.output) :
    run (V19DirectedGraphEvaluatorWord.word L e.val.1.val e.val.2.val) (basis q a) (basis q b) =
      if a = Function.update b (L.output 0)
        (xor (b (L.output 0)) ((C.toBinary.toReduction.target n x).graph e)) then 1 else 0 := by
  have report : out.output = C.toBinary.statement n x :=
    congrArg Result.output (Option.some.inj (complete.symm.trans (statement_run C n x)))
  exact statement_entry C n x L e a b (by simpa only [report] using loaded)

end
end OwfCommit.V19DirectedGraphEvaluatorCompiler
