import OwfCommit.Circuits.AdaptiveControl.AdaptiveVerifierProgram

namespace AdaptiveOperationChecks
open OwfCommit ClassicalInteraction GuessCircuitCost HamiltonianProtocol AdaptiveVerifierProgram

/-- When the delivered raw packet is the singleton [true], emit X on the first
private qubit. All other request prefixes in this test emit an empty one-qubit word. -/
private def selector : UniformWordMachine.Program := ⟨0,22,#v[
  .pop 0 5 5 1,
  .pop 0 5 2 5,
  .pop 0 5 5 3,
  .pop 0 5 4 5,
  .pop 0 5 5 11,
  .emit true 6,
  .emit false 7,
  .emit false 8,
  .emit false 9,
  .emit false 10,
  .halt,
  .emit true 12,
  .emit false 13,
  .emit true 14,
  .emit false 15,
  .emit true 16,
  .emit false 17,
  .emit false 18,
  .emit false 19,
  .emit false 20,
  .emit false 21,
  .emit false 22,
  .halt]⟩

-- The observer is unused by response delivery.
private def tables : Program := ⟨⟨selector,32,0⟩,SenderMachine.haltMachine⟩

private def delivered (n h : ℕ) (graph : Graph h) (i : Fin (SequentialSoundness.logSquaredRounds n))
    (hist : History h) (b : Bool) : AdaptiveVerifierQuery.Query :=
  request ⟨n,h,graph,2,i⟩ hist (.deliver [b])

private def block (b : Bool) : GateStream.Block :=
  ⟨1,if b then [FiniteGateSet.stepOf (.x 0)] else [],[],[]⟩

example (n h : ℕ) (graph : Graph h) (i : Fin (SequentialSoundness.logSquaredRounds n))
    (hist : History h) (b : Bool) :
    ((tables.gates.run n (delivered n h graph i hist b).encode).map
      UniformWordMachine.Result.output) = some (GateStream.encode (block b)) := by
  cases b <;> rfl

example (n h : ℕ) (graph : Graph h) (i : Fin (SequentialSoundness.logSquaredRounds n))
    (hist : History h) (b : Bool) :
    ((load tables (delivered n h graph i hist b)).map fun W => W.gates.length) =
      some (if b then 1 else 0) := by
  cases b <;> rfl

end AdaptiveOperationChecks
